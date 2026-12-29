import Lines.ForbidSheet
import Lines.SparseLGeom

/-! # The lengths of the edges of a small map: charges against multipliers -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Row}

/-- the excess of an edge given by its number -/
def xc (c : ℝ) (Y : Fin N → V) (ψ : ℕ → Fin N) (k : ℕ) : ℝ := Rows.ex c Y (ψ (k / 64)) (ψ (k % 64))

theorem ex_comm (x u : Fin N) : Rows.ex c Y u x = Rows.ex c Y x u := by unfold Rows.ex; rw [real_inner_comm]
theorem ex_anti (h : Anti τ Y) (x u : Fin N) : Rows.ex c Y (τ x) (τ u) = Rows.ex c Y x u := by unfold Rows.ex; rw [h.neg, h.neg, inner_neg_neg]

theorem ex_code (E : Embeds T τ p ψ) (h : Anti τ Y) {x y : ℕ} (hx : Lab p x) (hy : Lab p y) (lx : x < 64) (ly : y < 64) :
    xc c Y ψ (code x y) = Rows.ex c Y (ψ x) (ψ y) ∧ xc c Y ψ (code x y ^^^ 65) = Rows.ex c Y (ψ x) (ψ y) := by
  have a := anti_lt lx
  have b := anti_lt ly
  rw [code_eq]
  split_ifs
  · rw [xor65 ly]
    unfold xc
    rw [show (64 * x + y) / 64 = x by omega, show (64 * x + y) % 64 = y by omega, show (64 * anti x + anti y) / 64 = anti x by omega, show (64 * anti x + anti y) % 64 = anti y by omega,
      E.anti _ hx, E.anti _ hy, ex_anti h]
    exact ⟨rfl, rfl⟩
  · rw [xor65 a, anti_anti, anti_anti]
    unfold xc
    rw [show (64 * anti y + anti x) / 64 = anti y by omega, show (64 * anti y + anti x) % 64 = anti x by omega, show (64 * y + x) / 64 = y by omega, show (64 * y + x) % 64 = x by omega,
      E.anti _ hx, E.anti _ hy, ex_anti h, ex_comm]
    exact ⟨rfl, rfl⟩
theorem ex_key (E : Embeds T τ p ψ) (h : Anti τ Y) {x y : ℕ} (hx : Lab p x) (hy : Lab p y) (lx : x < 64) (ly : y < 64) : xc c Y ψ (key (code x y)) = Rows.ex c Y (ψ x) (ψ y) := by
  rw [key_eq]; split_ifs
  · exact (ex_code E h hx hy lx ly).1
  · exact (ex_code E h hx hy lx ly).2

/-! ### The table of the edges -/
theorem grow_spec : ∀ {l : List Ed} {a : ℕ}, grow a l = true → (∀ e ∈ l, a < e.k ∧ even e.k = true) ∧ (l.map Ed.k).Nodup
  | [], _, _ => by simp
  | e :: l, a, h => by
    simp only [grow, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := grow_spec h3
    refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨fun k => ?_, i2⟩⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨h1, h2⟩
      · exact ⟨h1.trans (i1 x hx).1, (i1 x hx).2⟩
    · obtain ⟨x, hx, e'⟩ := List.mem_map.mp k
      have := (i1 x hx).1; omega

theorem find_rec (d : Ed) (k : ℕ) : ∀ (l : List Ed), (l.map Ed.k).Nodup → ∀ e, e = List.rec (motive := fun _ => Ed) d (fun e _ ih => bif Nat.beq e.k k then e else ih) l → (e ∈ l ∧ e.k = k) ∨ (e = d ∧ ∀ f ∈ l, f.k ≠ k)
  | [], _, e, h => .inr ⟨h, by simp⟩
  | f :: l, nd, e, h => by
    by_cases q : f.k = k
    · rw [show List.rec (motive := fun _ => Ed) d (fun e _ ih => bif Nat.beq e.k k then e else ih) (f :: l) = f by
        show (bif Nat.beq f.k k then f else _) = f
        rw [Nat.beq_eq.mpr q]; rfl] at h
      subst h; exact .inl ⟨List.mem_cons_self, q⟩
    · have h : e = List.rec (motive := fun _ => Ed) d (fun e _ ih => bif Nat.beq e.k k then e else ih) l := by
        rw [h]
        show (bif Nat.beq f.k k then f else _) = _
        rw [show Nat.beq f.k k = false by rw [Bool.eq_false_iff]; exact fun j => q (Nat.beq_eq.mp j)]; rfl
      rcases find_rec d k l (List.nodup_cons.mp nd).2 e h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨List.mem_cons_of_mem _ h1, h2⟩
      · exact .inr ⟨h1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [q, h2 x hx]⟩
theorem find_spec (nd : (r.tab.map Ed.k).Nodup) (k : ℕ) : (find r k ∈ r.tab ∧ (find r k).k = k) ∨ (find r k = ⟨k, r.p0, -r.z, -r.z⟩ ∧ ∀ f ∈ r.tab, f.k ≠ k) := find_rec _ k _ nd _ rfl
theorem find_of (nd : (r.tab.map Ed.k).Nodup) {e : Ed} (h : e ∈ r.tab) : find r e.k = e := by
  rcases find_spec nd e.k with ⟨h1, h2⟩ | ⟨-, h2⟩
  · exact List.inj_on_of_nodup_map nd h1 h h2
  · exact absurd rfl (h2 e h)

theorem chg_eq (k : ℕ) : chg r k = if even k = true then (find r k).b else (find r (k ^^^ 65)).b' := by unfold chg; cases even k <;> rfl

theorem mask_bit {l : List ℕ} {k : ℕ} : (mask l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons a l ih =>
    have : mask (a :: l) = mask l ||| 1 <<< a := rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun h => h.elim .inr fun h => .inl h.symm, fun h => h.elim (fun h => .inr h.symm) .inl⟩

theorem load_sum {ι : Type*} (s : Finset ι) (k : ι → ℕ) (X : ι → ℝ) (inj : Set.InjOn k s) : ∀ l : List (ℕ × ℤ), (∀ e ∈ l, ∃ i ∈ s, k i = e.1) →
    ∑ i ∈ s, (load l (k i) : ℝ) * X i = (l.map fun e => (e.2 : ℝ) * ∑ i ∈ s.filter (fun i => k i = e.1), X i).sum
  | [], _ => by simp [load]
  | e :: l, h => by
    have q (i : ι) : (load (e :: l) (k i) : ℝ) = (if k i = e.1 then (e.2 : ℝ) else 0) + load l (k i) := by
      show ((bif Nat.beq e.1 (k i) then e.2 + load l (k i) else load l (k i) : ℤ) : ℝ) = _
      by_cases q : k i = e.1
      · rw [Nat.beq_eq.mpr q.symm, if_pos q]; push_cast [cond_true]; ring
      · rw [show Nat.beq e.1 (k i) = false by rw [Bool.eq_false_iff]; exact fun j => q (Nat.beq_eq.mp j).symm, if_neg q]; simp
    simp only [q, add_mul, sum_add_distrib]
    rw [load_sum s k X inj l fun x hx => h x (List.mem_cons_of_mem _ hx), List.map_cons, List.sum_cons, mul_sum, sum_filter]
    congr 1
    exact sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **The charges of the edges pay the multipliers.** -/
theorem balance (E : Embeds T τ p ψ) (F : Fine p.faces n) (H : IsHullA τ T c Y R g) (sep : Sep c Y) (hc : c < 1) (gr : grow 0 r.tab = true)
    (lk : (loads p r).all (fun e => r.tab.any fun t => Nat.beq t.k e.1) = true) (bl : bal r (mask (codes p.faces)) (loads p r) = true) :
    ((loads p r).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum ≤ ((codes p.faces).map fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k)).sum := by
  obtain ⟨ev, nd⟩ := grow_spec gr
  have inj : Set.InjOn Ed.k (r.tab.toFinset : Set Ed) := fun a ha b hb h => List.inj_on_of_nodup_map nd (by simpa using ha) (by simpa using hb) h
  have x0 (k : ℕ) (hk : k ∈ codes p.faces) : 0 ≤ xc c Y ψ k ∧ xc c Y ψ (k ^^^ 65) = xc c Y ψ k := by
    unfold codes at hk
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
    obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
    have a := ex_code (c := c) E H.anti (lab_mem (i, false) j) (lab_mem (i, false) (j + 1)) (F.rng i j).1 (F.rng i (j + 1)).1
    have e : T.edge (ψ (cr p.faces i j)) (ψ (cr p.faces i (j + 1))) := (tri_all (tr_tri E H.map H.reg) (i, false) j).a.edge
    refine ⟨?_, a.2.trans a.1.symm⟩
    show 0 ≤ xc c Y ψ (code (cr p.faces i j) (cr p.faces i (j + 1)))
    rw [show xc c Y ψ (code (cr p.faces i j) (cr p.faces i (j + 1))) = _ from a.1]
    exact div_nonneg (sub_nonneg.mpr (sep.2 _ _ (H.reg.ne e))) (by linarith)
  set D := codes p.faces with hD
  set G : ℕ → ℝ := fun k => ((chg r k : ℝ) + r.z) * xc c Y ψ (key k) with hG
  have right : (D.map G).sum = ∑ e ∈ r.tab.toFinset, ((if e.k ∈ D then (e.b : ℝ) + r.z else 0) + (if e.k ^^^ 65 ∈ D then (e.b' : ℝ) + r.z else 0)) * xc c Y ψ e.k := by
    rw [← List.sum_toFinset G F.nd]
    have z0 (k : ℕ) (hk : key k ∉ r.tab.map Ed.k) : G k = 0 := by
      have a : ∀ f ∈ r.tab, f.k ≠ key k := fun f hf h => hk (List.mem_map.mpr ⟨f, hf, h⟩)
      have b : find r (key k) = ⟨key k, r.p0, -r.z, -r.z⟩ := by
        rcases find_spec nd (key k) with ⟨h1, h2⟩ | h
        · exact absurd h2 (a _ h1)
        · exact h.1
      have : chg r k = -r.z := by
        rw [chg_eq]
        rw [key_eq] at b
        split_ifs at b ⊢ <;> rw [b]
      rw [hG]; dsimp only; rw [this]; push_cast; ring
    rw [← sum_filter_add_sum_filter_not D.toFinset (fun k => key k ∈ r.tab.map Ed.k), sum_eq_zero (s := D.toFinset.filter fun k => ¬ _) fun k hk => z0 k (mem_filter.mp hk).2, add_zero,
      ← sum_fiberwise_of_maps_to (t := (r.tab.map Ed.k).toFinset) (g := key) fun k hk => List.mem_toFinset.mpr (mem_filter.mp hk).2, List.sum_toFinset _ nd, List.map_map,
      List.sum_toFinset _ (List.Nodup.of_map _ nd)]
    congr 1
    refine List.map_congr_left fun e he => ?_
    have ek := (ev e he).2
    have fe := find_of nd he
    have ne : e.k ≠ e.k ^^^ 65 := fun h => by have := even_xor (c := e.k); rw [← h, ek] at this; simp at this
    have s : (D.toFinset.filter fun k => key k ∈ r.tab.map Ed.k).filter (fun k => key k = e.k) = ({e.k, e.k ^^^ 65} : Finset ℕ).filter fun k => k ∈ D := by
      ext k
      simp only [mem_filter, List.mem_toFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; have := of_key k; rw [h3] at this; exact ⟨this, h1⟩
      · rintro ⟨h | h, h2⟩
        · have : key k = e.k := by rw [h, key_of ek]
          exact ⟨⟨h2, by rw [this]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩, this⟩
        · have : key k = e.k := by rw [h, key_xor, key_of ek]
          exact ⟨⟨h2, by rw [this]; exact List.mem_map.mpr ⟨e, he, rfl⟩⟩, this⟩
    have g1 : G e.k = ((e.b : ℝ) + r.z) * xc c Y ψ e.k := by
      rw [hG]; dsimp only; rw [key_of ek, chg_eq, if_pos ek, fe]
    have g2 : G (e.k ^^^ 65) = ((e.b' : ℝ) + r.z) * xc c Y ψ e.k := by
      rw [hG]; dsimp only; rw [key_xor, key_of ek, chg_eq, if_neg (by rw [even_xor, ek]; simp), xor_xor65, fe]
    show ∑ k ∈ (D.toFinset.filter fun k => key k ∈ r.tab.map Ed.k).filter (fun k => key k = e.k), G k = _
    rw [s, sum_filter, sum_pair ne, g1, g2]
    split_ifs <;> ring
  have left : ((loads p r).map fun e => (e.2 : ℝ) * xc c Y ψ e.1).sum = ∑ e ∈ r.tab.toFinset, (load (loads p r) e.k : ℝ) * xc c Y ψ e.k := by
    have lk' : ∀ e ∈ loads p r, ∃ i ∈ r.tab.toFinset, i.k = e.1 := fun e he => by
      obtain ⟨t, ht, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp lk e he)
      exact ⟨t, List.mem_toFinset.mpr ht, Nat.beq_eq.mp h⟩
    rw [load_sum r.tab.toFinset Ed.k (fun e => xc c Y ψ e.k) inj (loads p r) lk']
    congr 1
    refine List.map_congr_left fun e he => ?_
    obtain ⟨i, hi, h⟩ := lk' e he
    have : r.tab.toFinset.filter (fun j => j.k = e.1) = {i} := by
      ext j; rw [mem_filter, mem_singleton]
      exact ⟨fun k => inj (by simpa using k.1) (by simpa using hi) (k.2.trans h.symm), fun k => by rw [k]; exact ⟨hi, h⟩⟩
    rw [this, sum_singleton, h]
  rw [left, right]
  refine sum_le_sum fun e he => ?_
  have b := List.all_eq_true.mp bl e (List.mem_toFinset.mp he)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, mask_bit] at b
  obtain ⟨b1, b2⟩ := b
  have pos : 0 ≤ xc c Y ψ e.k := by
    rcases b1 with h | h
    · exact (x0 _ h).1
    · have := x0 (e.k ^^^ 65) h; rw [xor_xor65] at this; rw [this.2]; exact this.1
  refine mul_le_mul_of_nonneg_right ?_ pos
  have cs (P : Prop) (t : Bool) (h : t = true ↔ P) (a : ℤ) : ((bif t then a else 0 : ℤ) : ℝ) = if P then (a : ℝ) else 0 := by
    cases t
    · rw [if_neg fun k => by simpa using h.mpr k]; simp
    · rw [if_pos (h.mp rfl)]; simp
  have b3 : (load (loads p r) e.k : ℝ) ≤ _ := Int.cast_le.mpr b2
  rw [Int.cast_add, cs _ _ mask_bit, cs _ _ mask_bit] at b3
  push_cast at b3
  exact b3

end Lines.Forbid
end

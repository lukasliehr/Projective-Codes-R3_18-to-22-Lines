import Lines.ForbidRimK
import Lines.RimBal
import Lines.RimSum
import Lines.RimCount

/-! # The rim layer: labels, known darts, gaps and degrees of the vertices of a small map -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Lines.Forbid.Rim
open Tammes Hull27 Hull27.Atlas Star Lines.Gen
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {p : Pat} {ψ : ℕ → Fin N} {r : Rw} {ds : List (ℕ × ℕ)} {F : Fs} {a b : ℕ}

/-! ### Labels -/
/-- `a → b` is a dart of a known triangle, on one of the two sheets -/
def PP (F : Fs) (a b : ℕ) : Prop := ∃ (e : Fin F.length × Bool) (j : Fin 3), lab F e j = a ∧ lab F e (j + 1) = b

theorem PP.lab (h : PP p.faces a b) : Lab p a ∧ Lab p b := by obtain ⟨e, j, rfl, rfl⟩ := h; exact ⟨lab_mem _ _, lab_mem _ _⟩
theorem PP.rng (H : Fine F n) (h : PP F a b) : a < 64 ∧ b < 64 ∧ a / 2 ≠ b / 2 := by
  obtain ⟨e, j, rfl, rfl⟩ := h; exact ⟨(H.lab_rng e j).1, (H.lab_rng e (j + 1)).1, (H.lab_rng e j).2.2⟩
theorem mem_codes {k : ℕ} (h : k ∈ codes F) : ∃ a b, PP F a b ∧ code a b = k := by
  unfold codes at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
  exact ⟨_, _, ⟨(i, false), j, rfl, rfl⟩, rfl⟩
theorem PP.code_mem (H : Fine F n) (h : PP F a b) : code a b ∈ codes F := by
  obtain ⟨⟨i, s⟩, j, rfl, rfl⟩ := h
  rw [H.code_lab i s j]
  exact List.mem_map.mpr ⟨_, mem_crns.mpr ⟨i, _, rfl⟩, rfl⟩
theorem PP_code (H : Fine F n) (ha : a < 64) (hb : b < 64) : code a b ∈ codes F ↔ PP F a b := by
  refine ⟨fun k => ?_, PP.code_mem H⟩
  unfold codes at k
  obtain ⟨q, hq, k⟩ := List.mem_map.mp k
  obtain ⟨i, j, rfl⟩ := mem_crns.mp hq
  have k : code (cr F i j) (cr F i (j + 1)) = code a b := k
  rcases code_inj (H.rng i j).1 (H.rng i (j + 1)).1 ha hb k with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact ⟨(i, false), j, k1, k2⟩
  · refine ⟨(i, true), sg j, ?_, ?_⟩
    · rw [(lab_true i (sg j)).1, sg_sg, k2, anti_anti]
    · rw [(lab_true i (sg j)).2, sg_sg, k1, anti_anti]
theorem PP.anti (H : Fine F n) (h : PP F a b) : PP F (Lines.Gen.anti b) (Lines.Gen.anti a) := by
  obtain ⟨ha, hb, ne⟩ := h.rng H
  rw [← PP_code H (anti_lt hb) (anti_lt ha), code_anti ne]; exact h.code_mem H
theorem seen_iff (H : Fine F n) (ha : a < 64) (hb : b < 64) : seen F a b = true ↔ PP F a b := by
  rw [← PP_code H ha hb]; unfold seen; exact List.contains_iff_mem

theorem key_comm (ha : a < 64) (hb : b < 64) (ne : a / 2 ≠ b / 2) : key (code b a) = key (code a b) := by rw [← code_swap ha hb ne, key_xor]
theorem key_half (ha : a < 64) (hb : b < 64) (ne : a / 2 ≠ b / 2) :
    (key (code a b) / 128 = a / 2 ∧ key (code a b) % 64 / 2 = b / 2) ∨ (key (code a b) / 128 = b / 2 ∧ key (code a b) % 64 / 2 = a / 2) := by
  have one {x y : ℕ} (hx : x < 64) (hy : y < 64) : (code x y / 128 = x / 2 ∧ code x y % 64 / 2 = y / 2) ∨ (code x y / 128 = y / 2 ∧ code x y % 64 / 2 = x / 2) := by
    have a1 := anti_lt hx; have a2 := anti_div x; have a3 := anti_div y
    rw [code_eq]; split_ifs <;> omega
  rw [key_eq]; split_ifs
  · exact one ha hb
  · rw [code_swap ha hb ne]; exact (one hb ha).symm
theorem key_inj {k k' : ℕ} (h : key k = key k') : k = k' ∨ k = k' ^^^ 65 := by
  rcases of_key k with h1 | h1 <;> rcases of_key k' with h2 | h2 <;> rw [h] at h1
  · exact .inl (h1.trans h2.symm)
  · right; rw [h2, xor_xor65]; exact h1
  · right; rw [h1, ← h2]
  · exact .inl (h1.trans h2.symm)

/-- the label of a vertex -/
def ix (p : Pat) (ψ : ℕ → Fin N) (v : Fin N) : ℕ := if h : ∃ a, Lab p a ∧ ψ a = v then Classical.choose h else 0
theorem ix_of (E : Embeds T τ p ψ) (h : Lab p a) : ix p ψ (ψ a) = a := by
  have k : ∃ b, Lab p b ∧ ψ b = ψ a := ⟨a, h, rfl⟩
  unfold ix; rw [dif_pos k]; exact E.inj _ _ (Classical.choose_spec k).1 h (Classical.choose_spec k).2

/-- the known darts of the hull -/
def Kd (p : Pat) (ψ : ℕ → Fin N) (x u : Fin N) : Prop := ∃ a b, PP p.faces a b ∧ ψ a = x ∧ ψ b = u
theorem Kd_iff (E : Embeds T τ p ψ) (ha : Lab p a) (hb : Lab p b) : Kd p ψ (ψ a) (ψ b) ↔ PP p.faces a b :=
  ⟨fun ⟨a', b', h, e1, e2⟩ => by rwa [E.inj _ _ h.lab.1 ha e1, E.inj _ _ h.lab.2 hb e2] at h, fun h => ⟨a, b, h, rfl, rfl⟩⟩

/-! ### The situation of a row -/
structure Cx (T : Atlas N) (τ : Equiv.Perm (Fin N)) (c : ℝ) (Y : Fin N → V) (R g : Fin N → Fin N → ℝ) (p : Pat) (ψ : ℕ → Fin N) (r : Rw) (ds : List (ℕ × ℕ)) : Prop where
  E : Embeds T τ p ψ
  F : Fine p.faces r.s.length
  H : IsHullA τ T c Y R g
  sep : Sep c Y
  h0 : 0 ≤ c
  h1 : c < 1
  h2 : 1 ≤ 2 * c ^ 2
  C : Cls T ds
  Q : Ready p r.toRow
  eq : r.cls.map (fun e => (e.d, e.q)) = ds
  tk : ∀ k ∈ codes p.faces, ∃ t ∈ r.tab, t.k = key k
  hn : ∀ i < r.s.length, 1 ≤ nc p.faces i

variable (X : Cx T τ c Y R g p ψ r ds)
include X

theorem Cx.lt (ha : Lab p a) : a < 64 := by obtain ⟨e, j, rfl⟩ := lab_iff.mp ha; exact (X.F.lab_rng e j).1
theorem Cx.nc1 (ha : Lab p a) : 1 ≤ nc p.faces (a / 2) := by obtain ⟨e, j, rfl⟩ := lab_iff.mp ha; exact X.hn _ (X.F.lab_rng e j).2.1
theorem Cx.edge {x u : Fin N} (h : Kd p ψ x u) : T.edge x u := by
  obtain ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩ := h
  exact (tri_all (tr_tri X.E X.H.map X.H.reg) e j).a.edge
theorem Cx.whole : Whole T (Kd p ψ) := fun x u y t h => by
  obtain ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩ := h
  have k := (tri_all (tr_tri X.E X.H.map X.H.reg) e j).a.next
  have : y = tr p ψ e (j + 2) := t.a.next.symm.trans k
  exact ⟨lab p.faces e (j + 1), lab p.faces e (j + 1 + 1), ⟨e, j + 1, rfl, rfl⟩, rfl, by rw [this, j4]; rfl⟩
theorem Cx.half (ha : Lab p a) (hb : Lab p b) (e : T.edge (ψ a) (ψ b)) : a / 2 ≠ b / 2 := fun h => by
  have q := anti_eq a
  by_cases k : b = a
  · subst k; exact X.H.reg.ne e rfl
  · have : b = Lines.Gen.anti a := by omega
    rw [this, X.E.anti _ ha] at e
    have l := X.H.toMetric.prod_lo X.h0 e
    rw [X.H.anti.neg, inner_neg_right, real_inner_self_eq_norm_sq, X.sep.1] at l
    linarith [X.h2]

/-- the known corners -/
theorem Cx.kn_card (ha : Lab p a) : (kn T (Kd p ψ) (ψ a)).card = nc p.faces (a / 2) := by
  rw [← (pv_card X.E X.F ha).1]
  congr 1
  ext x
  rw [kn, mem_filter, mem_nbr, mem_image]
  constructor
  · rintro ⟨-, _, _, ⟨e, j, rfl, rfl⟩, rfl, h⟩
    refine ⟨(e, j + 1), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩
    show tr p ψ e (j + 1 + 2) = _
    rw [show j + 1 + 2 = j by fin_cases j <;> rfl]; rfl
  · rintro ⟨e, he, rfl⟩
    have he : tr p ψ e.1 e.2 = ψ a := (mem_filter.mp he).2
    have k : Kd p ψ (pv p ψ e) (ψ a) := ⟨_, _, ⟨e.1, e.2 + 2, rfl, rfl⟩, rfl, by rw [j3]; exact he⟩
    exact ⟨X.H.reg.rev (X.edge k), k⟩

/-- the ends of the known edges at a vertex -/
theorem Cx.ends (ha : Lab p a) {x : Fin N} : x ∈ kn T (Kd p ψ) (ψ a) ∪ gp T (Kd p ψ) (ψ a) ↔ ∃ b, (PP p.faces b a ∨ PP p.faces a b) ∧ ψ b = x := by
  rw [mem_union, kn, gp, mem_filter, mem_filter, mem_nbr]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, -, h⟩)
    · obtain ⟨b, a', h, rfl, e⟩ := h
      rw [X.E.inj _ _ h.lab.2 ha e] at h; exact ⟨b, .inl h, rfl⟩
    · obtain ⟨a', b, h, e, rfl⟩ := h
      rw [X.E.inj _ _ h.lab.1 ha e] at h; exact ⟨b, .inr h, rfl⟩
  · rintro ⟨b, h, rfl⟩
    by_cases k : Kd p ψ (ψ b) (ψ a)
    · exact .inl ⟨X.H.reg.rev (X.edge k), k⟩
    · have h : Kd p ψ (ψ a) (ψ b) := h.elim (fun h => absurd ⟨_, _, h, rfl, rfl⟩ k) fun h => ⟨_, _, h, rfl, rfl⟩
      exact .inr ⟨X.edge h, k, h⟩

/-- **Edges at a vertex: one more than corners for each run of known corners** -/
theorem Cx.nb_eq (ha : Lab p a) : nb r.toRow (a / 2) = (kn T (Kd p ψ) (ψ a)).card + (gp T (Kd p ψ) (ψ a)).card := by
  obtain ⟨ev, nd⟩ := grow_spec X.Q.gr
  have la := X.lt ha
  set P : ℕ → Bool := fun k => Nat.beq (Nat.div k 128) (a / 2) || Nat.beq (Nat.div (Nat.mod k 64) 2) (a / 2) with hP
  have hP' (k : ℕ) : P k = true ↔ k / 128 = a / 2 ∨ k % 64 / 2 = a / 2 := by
    rw [hP]; dsimp only; rw [Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq]; rfl
  have e1 : nb r.toRow (a / 2) = (((r.tab.map Ed.k).filter P).toFinset).card := by
    rw [List.toFinset_card_of_nodup (nd.filter _), ← List.countP_eq_length_filter, List.countP_map]; rfl
  have near {b : ℕ} (h : PP p.faces b a ∨ PP p.faces a b) : Lab p b ∧ b < 64 ∧ b / 2 ≠ a / 2 := by
    rcases h with h | h
    · exact ⟨h.lab.1, (h.rng X.F).1, (h.rng X.F).2.2⟩
    · exact ⟨h.lab.2, (h.rng X.F).2.1, (h.rng X.F).2.2.symm⟩
  rw [e1, ← card_union_of_disjoint (kn_gp X.H.reg X.whole _)]
  symm
  refine card_bij (fun x _ => key (code (ix p ψ x) a)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨b, h, rfl⟩ := (X.ends ha).mp hx
    obtain ⟨lb, b1, b2⟩ := near h
    rw [ix_of X.E lb, List.mem_toFinset, List.mem_filter, hP']
    constructor
    · obtain ⟨t, ht, e⟩ : ∃ t ∈ r.tab, t.k = key (code b a) := by
        rcases h with h | h
        · exact X.tk _ (h.code_mem X.F)
        · rw [key_comm la b1 b2.symm]; exact X.tk _ (h.code_mem X.F)
      exact List.mem_map.mpr ⟨t, ht, e⟩
    · rcases key_half b1 la b2 with h | h
      · exact .inr h.2
      · exact .inl h.1
  · intro x hx y hy e
    obtain ⟨b, h, rfl⟩ := (X.ends ha).mp hx
    obtain ⟨d, h', rfl⟩ := (X.ends ha).mp hy
    obtain ⟨lb, b1, b2⟩ := near h
    obtain ⟨ld, d1, d2⟩ := near h'
    rw [ix_of X.E lb, ix_of X.E ld] at e
    congr 1
    have q := anti_eq a
    have q' := anti_eq d
    have m := anti_div a
    rcases key_inj e with e | e
    · rcases code_inj b1 la d1 la e with ⟨e, -⟩ | ⟨e, -⟩
      · exact e
      · exact absurd (by rw [e, anti_div]) b2
    · rw [code_swap d1 la d2] at e
      rcases code_inj b1 la la d1 e with ⟨e, -⟩ | ⟨-, e⟩
      · exact absurd (by rw [e]) b2
      · omega
  · intro k hk
    rw [List.mem_toFinset, List.mem_filter, hP'] at hk
    obtain ⟨hk, hi⟩ := hk
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hk
    obtain ⟨u, v, h, e⟩ : ∃ u v, PP p.faces u v ∧ key (code u v) = t.k := by
      rcases X.Q.seen t ht with s | s <;> obtain ⟨u, v, h, e⟩ := mem_codes s <;> refine ⟨u, v, h, ?_⟩ <;> rw [e]
      · exact key_of (ev t ht).2
      · rw [key_xor]; exact key_of (ev t ht).2
    obtain ⟨u1, v1, ne⟩ := h.rng X.F
    rw [← e] at hi ⊢
    have qu := anti_eq u; have qv := anti_eq v; have qa := anti_eq a
    have fin {b : ℕ} (h : PP p.faces b a ∨ PP p.faces a b) (e : key (code b a) = key (code u v)) :
        ∃ x, ∃ (_ : x ∈ kn T (Kd p ψ) (ψ a) ∪ gp T (Kd p ψ) (ψ a)), key (code (ix p ψ x) a) = key (code u v) :=
      ⟨ψ b, (X.ends ha).mpr ⟨b, h, rfl⟩, by rw [ix_of X.E (near h).1]; exact e⟩
    have or : u / 2 = a / 2 ∨ v / 2 = a / 2 := by rcases key_half u1 v1 ne with h | h <;> omega
    rcases or with q | q
    · by_cases k : a = u
      · subst k; exact fin (.inr h) (key_comm u1 v1 ne)
      · have k : a = Lines.Gen.anti u := by omega
        subst k; exact fin (.inl (h.anti X.F)) (by rw [code_anti ne])
    · by_cases k : a = v
      · subst k; exact fin (.inl h) rfl
      · have k : a = Lines.Gen.anti v := by omega
        subst k; exact fin (.inr (h.anti X.F)) (by rw [code_anti ne.symm, key_comm u1 v1 ne])

theorem Cx.gaps_eq (ha : Lab p a) : gaps r p.faces (a / 2) = (gp T (Kd p ψ) (ψ a)).card := by
  show nb r.toRow (a / 2) - nc p.faces (a / 2) = _
  rw [X.nb_eq ha, X.kn_card ha]; omega

/-- the entry of the degree of a vertex -/
theorem Cx.may (ha : Lab p a) : ce r.toRow (T.nbr (ψ a)).card ∈ r.cls ∧ (ce r.toRow (T.nbr (ψ a)).card).d = (T.nbr (ψ a)).card ∧ Forbid.may p r.toRow (a / 2) (ce r.toRow (T.nbr (ψ a)).card) = true := by
  obtain ⟨m1, m2⟩ := ce_mem (r := r.toRow) X.eq X.C (ψ a)
  refine ⟨m1, m2, may_of X.E X.F X.H X.C X.Q ha (X.nc1 ha) ?_ m2.symm⟩
  rw [← X.eq]; exact List.mem_map.mpr ⟨_, m1, rfl⟩

theorem Cx.closes (ha : Lab p a) (h : Rim.closes r p a = true) : (T.nbr (ψ a)).card = (kn T (Kd p ψ) (ψ a)).card + 1 := by
  obtain ⟨m1, m2, m3⟩ := X.may ha
  unfold Rim.closes at h
  rw [Bool.and_eq_true] at h
  have k := List.all_eq_true.mp h.2 _ m1
  have m3 : Forbid.may p r.toRow (Nat.div a 2) _ = true := m3
  rw [m3, Bool.not_true, Bool.false_or, Nat.beq_eq, m2] at k
  rw [X.kn_card ha]; exact k
theorem Cx.wide (ha : Lab p a) (h : Rim.wide r p a = true) : (gp T (Kd p ψ) (ψ a)).card = 1 ∧ (T.nbr (ψ a)).card ≠ (kn T (Kd p ψ) (ψ a)).card + 1 := by
  obtain ⟨m1, m2, m3⟩ := X.may ha
  unfold Rim.wide at h
  rw [Bool.and_eq_true, Nat.beq_eq] at h
  have k := List.all_eq_true.mp h.2 _ m1
  have m3 : Forbid.may p r.toRow (Nat.div a 2) _ = true := m3
  rw [m3, Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, m2] at k
  exact ⟨(X.gaps_eq ha).symm.trans h.1, by rw [X.kn_card ha]; exact k⟩

/-! ### Sums over the known darts and over the missing darts of the rim -/
theorem Cx.ds_known (G : Fin N → Fin N → ℝ) (φ : ℕ → ℝ) (h : ∀ a b, PP p.faces a b → G (ψ a) (ψ b) = φ (code a b)) :
    Star.ds T (fun x u => if Kd p ψ x u then G x u else 0) = 2 * ((codes p.faces).map φ).sum := by
  have inj := dart_inj X.E X.F
  have k := ds_extend (T := T) (dart (tr p ψ)) inj (fun e => (tri_all (tr_tri X.E X.H.map X.H.reg) e.1 e.2).a.edge) (fun e => φ (code (lab p.faces e.1 e.2) (lab p.faces e.1 (e.2 + 1)))) fun _ => 0
  rw [← sum_codes X.F φ]
  have z : Star.ds T (fun _ _ => (0 : ℝ)) = 0 := by simp [Star.ds]
  rw [z, zero_add] at k
  simp only [sub_zero] at k
  rw [← k]
  refine ds_congr fun x u _ => ?_
  by_cases q : Kd p ψ x u
  · rw [if_pos q]
    obtain ⟨_, _, ⟨e, j, rfl, rfl⟩, rfl, rfl⟩ := q
    rw [h _ _ ⟨e, j, rfl, rfl⟩]
    exact (inj.extend_apply (fun e : (Fin p.faces.length × Bool) × Fin 3 => φ (code (lab p.faces e.1 e.2) (lab p.faces e.1 (e.2 + 1)))) _ (e, j)).symm
  · rw [if_neg q, Function.extend_apply']
    rintro ⟨⟨e, j⟩, k⟩
    exact q ⟨_, _, ⟨e, j, rfl, rfl⟩, congrArg Prod.fst k, congrArg Prod.snd k⟩

theorem Cx.ds_rim (G : Fin N → Fin N → ℝ) (φ : ℕ → ℝ) (h : ∀ a b, PP p.faces a b → G (ψ b) (ψ a) = φ (code a b)) :
    Star.ds T (fun x u => if Rm (Kd p ψ) x u then G x u else 0) = 2 * ((codes p.faces).map fun k => if k ^^^ 65 ∈ codes p.faces then 0 else φ k).sum := by
  rw [← ds_rev X.H.reg, ← X.ds_known (fun x u => if Kd p ψ u x then 0 else G u x) _ fun a b k => ?_]
  · refine ds_congr fun x u _ => ?_
    unfold Rm
    by_cases q : Kd p ψ x u <;> by_cases q' : Kd p ψ u x <;> simp [q, q']
  · obtain ⟨ha, hb, ne⟩ := k.rng X.F
    have q : code a b ^^^ 65 ∈ codes p.faces ↔ Kd p ψ (ψ b) (ψ a) := by rw [code_swap ha hb ne, PP_code X.F hb ha, Kd_iff X.E k.lab.2 k.lab.1]
    by_cases s : Kd p ψ (ψ b) (ψ a)
    · rw [if_pos s, if_pos (q.mpr s)]
    · rw [if_neg s, if_neg fun t => s (q.mp t), h _ _ k]
end Lines.Forbid.Rim
end

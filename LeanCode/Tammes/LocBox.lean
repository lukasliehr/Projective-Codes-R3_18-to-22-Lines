import Tammes.LocBoxK
import Tammes.LocTree
import Tammes.MainTree

/-! # Contraction steps in any box around any centre: soundness

`Frame.sound`: two configurations `X` (the centre) and `Y` with the same oriented triangulation; when the start state is right, a state at a leaf of the tree is right.
`Frame.dead`, `Frame.near`: the forms for the boxes of a chain. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

theorem sub_sound {a b : Iv} (h : sub a b = true) {r : ℝ} (k : In b r) : In a r := by
  simp only [sub, Bool.and_eq_true, le_iff] at h
  have h1 : (a.lo : ℝ) ≤ b.lo := by exact_mod_cast h.1
  have h2 : (b.hi : ℝ) ≤ a.hi := by exact_mod_cast h.2
  exact ⟨h1.trans k.1, k.2.trans h2⟩

theorem subs_sound {X Y : ℕ → V} : ∀ {l k : List Iv} {E : List (ℕ × ℕ)}, subs l k = true → Rt X Y E k → Rt X Y E l
  | [], [], _, _, r => r
  | [], _ :: _, _, h, _ => by simp [subs] at h
  | _ :: _, [], _, h, _ => by simp [subs] at h
  | a :: l, b :: k, _, h, r => by
    simp only [subs, Bool.and_eq_true] at h
    cases r with
    | cons r1 r2 => exact .cons (sub_sound h.1 r1) (subs_sound h.2 r2)

theorem has_getD {i j n : ℕ} {E : List (ℕ × ℕ)} (e : has i j [E.getD n (0, 0)] = true) (l : n < E.length) : has i j E = true := by
  rw [has_iff, List.mem_singleton, List.mem_singleton, List.getD_eq_getElem _ _ l] at e
  refine has_iff.mpr ?_
  rcases e with e | e
  · exact Or.inl (by rw [e]; exact List.getElem_mem l)
  · exact Or.inr (by rw [e]; exact List.getElem_mem l)

/-- what a frame gives for a configuration `Y` in its large box -/
theorem Frame.core (F : Frame) (ok : F.ok = true) {X Y : Fin F.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT F.T X) (hY : ∀ i, ‖Y i‖ = 1)
    {E : List (Fin F.N × Fin F.N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = F.E)
    {M : List (Triple F.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = F.M)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2))
    (big : Rt (ex X) (ex Y) F.E F.big) : ∃ Con : ℕ → ℕ → Bool, F.es.map (fun e => e.1.ix) = List.range F.E.length ∧
      (∀ e ∈ F.es, (e.1.At F.E ∧ e.2.At F.E) ∧ (Val Con (ex X) (ex Y) e.1.k ∧ Val Con (ex X) (ex Y) e.2.k) ∧
        (e.1.k.a < F.N ∧ e.1.k.b < F.N ∧ e.1.k.c < F.N) ∧ (e.2.k.a < F.N ∧ e.2.k.b < F.N ∧ e.2.k.c < F.N)) ∧
      ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
        (F.es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con (ex X) (ex Y) (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
          + Fg w (pth Con (ex X) (ex Y) (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del (ex X) (ex Y) e.1.k.b e.1.k.c).sum = 0 := by
  simp only [Frame.ok, Bool.and_eq_true, all_iff, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨tm, perm⟩, chains⟩, short⟩, pos⟩, idx⟩, -⟩ := ok
  have mM (f : N3) (h : f ∈ F.M) : ∃ g ∈ M, f = ((g.1 : ℕ), (g.2.1 : ℕ), (g.2.2 : ℕ)) := by
    rw [← hM] at h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    exact ⟨g, hg, e.symm⟩
  have oX : ∀ f ∈ M, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ F.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have q := pos _ m
    dsimp only at q
    rw [one_mul]
    exact dt_sound (T := F.T) hT hX f.1 f.2.1 f.2.2 q
  let Con (i j : ℕ) : Bool := has i j F.C
  have pt (i j : ℕ) (h : has i j F.E = true) : ∃ a b : Fin F.N, (a : ℕ) = i ∧ (b : ℕ) = j := by
    rw [← hE, has_iff] at h
    rcases h with h | h <;> obtain ⟨e, he, hh⟩ := List.mem_map.mp h <;> rw [Prod.ext_iff] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · exact ⟨_, _, rfl, rfl⟩
    · exact ⟨_, _, rfl, rfl⟩
  have side (i j n : ℕ) (x d : Iv) (k : Bool) (h : F.side i j n x d k = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = Con i j ∧ (n < F.E.length ∧ has i j [F.E.getD n (0, 0)] = true) := by
    simp only [Frame.side, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨e, l⟩, hk⟩, a⟩, b⟩ := h
    obtain ⟨a', b', rfl, rfl⟩ := pt i j (has_getD e l)
    refine ⟨?_, sub_sound b (del_has (X := ex X) (Y := ex Y) e ▸ big.get n l), hk, l, e⟩
    unfold ip; rw [ex_val, ex_val]; exact near_sound hT hX a' b' a
  have cv (t : Tm) (h : F.tmOk t = true) : Val Con (ex X) (ex Y) t.k ∧ cornerOk t.k = true ∧ (F.loose.elem (tri t.k) = false → wideOk t.k = true) ∧ t.At F.E := by
    simp only [Frame.tmOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ _ a
    have b' := side _ _ _ _ _ _ b
    have c' := side _ _ _ _ _ _ c
    refine ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2.1, b'.2.2.1, c'.2.2.1⟩, d, fun lo => ?_, ⟨a'.2.2.2, b'.2.2.2, c'.2.2.2⟩⟩
    have lo' : F.loose.elem (t.k.a, t.k.b, t.k.c) = false := lo
    rw [lo', Bool.or_false] at w; exact w
  let ed (e : Tm × Tm) : Edge := ⟨0, e.1.k, e.2.k⟩
  have sy : ∀ i j, Con i j = Con j i := fun i j => has_comm i j _
  have ck (n : ℕ) (n0 : 0 < n) : Base n (F.es.map ed) F.M F.chains (fun f => F.loose.elem f) := by
    refine ⟨n0, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, ?_, fun c hc => by have := short c hc; rw [arc_eq] at this; exact this⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.1, (cv _ (tm e' he').1.1.2).2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.2.1, (cv _ (tm e' he').1.1.2).2.2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have t := tm e' he'
      unfold K.twin
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, ed]
      refine ⟨⟨t.1.2, t.2⟩, ?_⟩
      rw [(cv _ t.1.1.1).1.kx, (cv _ t.1.1.2).1.kx, t.1.2, t.2]
      exact sy _ _
    · rw [List.flatMap_map]; exact List.isPerm_iff.mp perm
    · have := List.isPerm_iff.mp chains
      simp only [arc_eq] at this
      exact this
  have sgn {Z : Fin F.N → V} {t : ℝ} (h : ∀ f ∈ M, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ F.M, 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mM f hf
    simp only [ex_val]
    exact h g hg
  have small (t : Tm) (h : F.tmOk t = true) : t.k.a < F.N ∧ t.k.b < F.N ∧ t.k.c < F.N := by
    simp only [Frame.tmOk, Frame.side, Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨a, b⟩, -⟩, -⟩, -⟩ := h
    obtain ⟨a', b', h1, h2⟩ := pt _ _ (has_getD a.1.1.1.1 a.1.1.1.2)
    obtain ⟨a'', b'', h3, h4⟩ := pt _ _ (has_getD b.1.1.1.1 b.1.1.1.2)
    exact ⟨h3 ▸ a''.2, h1 ▸ a'.2, h2 ▸ b'.2⟩
  refine ⟨Con, idx, fun e he => ⟨⟨(cv _ (tm e he).1.1.1).2.2.2, (cv _ (tm e he).1.1.2).2.2.2⟩, ⟨(cv _ (tm e he).1.1.1).1, (cv _ (tm e he).1.1.2).1⟩,
    small _ (tm e he).1.1.1, small _ (tm e he).1.1.2⟩, fun w n n0 => ?_⟩
  have := (ck n n0).relation (X := ex X) (Y := ex Y) ⟨ex_unit hX, ex_unit hY, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨(cv _ (tm e' he').1.1.1).1, (cv _ (tm e' he').1.1.2).1⟩, sy⟩ w
  simp only [List.map_map] at this
  exact this

/-- from the state `start` every configuration comes to a state with `fin` -/
def Frame.Goes (F : Frame) (start : List Iv) (fin : List Iv → Bool) : Prop :=
  ∀ ⦃X Y : Fin F.N → V⦄ (_ : ∀ i, ‖X i‖ = 1) (_ : NearT F.T X) (_ : ∀ i, ‖Y i‖ = 1)
    ⦃E : List (Fin F.N × Fin F.N)⦄ (_ : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = F.E)
    ⦃M : List (Triple F.N)⦄ (_ : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = F.M)
    ⦃s : ℝ⦄ (_ : s = 1 ∨ s = -1) (_ : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)),
    Rt (ex X) (ex Y) F.E start → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st

/-- **The tree of a frame.** -/
theorem Frame.goes_run (F : Frame) (ok : F.ok = true) {start : List Iv} {t : Tree} {fin : List Iv → Bool} (g : F.run start t fin = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Frame.run, Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  exact Tree.sound (step_sound (m := F.m) idx (fun e he => (h e he).1) (fun e he => (h e he).2.1) rel) t start g.2 r

/-! ## a centre from a table -/

theorem exists_unit {T : List (List Int)} {N : ℕ} (h : unitOk T N = true) : ∃ X : Fin N → V, (∀ i, ‖X i‖ = 1) ∧ NearT T X := by
  have key (i : Fin N) : ∃ x : V, ‖x‖ = 1 ∧ ∀ m : Fin 3, |x m - (co T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
    let t : V := WithLp.toLp 2 fun m => (co T i m : ℝ) / 10 ^ 12
    have n : ‖t‖ ^ 2 = (gr T i i : ℝ) / 10 ^ 24 := by
      rw [← real_inner_self_eq_norm_sq, inner3]
      simp only [t, gr, Fin.val_zero, Fin.val_one, Fin.val_two]
      push_cast; ring
    have g := (all_iff.mp h) i (List.mem_range.mpr i.2)
    simp only [Bool.and_eq_true, le_iff] at g
    unfold e12 at g
    have g1 : (-(5 * 1000000000000) : ℝ) ≤ gr T i i - 1000000000000 * 1000000000000 := by exact_mod_cast g.1
    have g2 : (gr T i i - 1000000000000 * 1000000000000 : ℝ) ≤ 5 * 1000000000000 := by exact_mod_cast g.2
    have a1 : -(5 / 10 ^ 12 : ℝ) ≤ ‖t‖ ^ 2 - 1 := by rw [n]; linarith
    have a2 : ‖t‖ ^ 2 - 1 ≤ (5 / 10 ^ 12 : ℝ) := by rw [n]; linarith
    have t0 := norm_nonneg t
    have b : |1 - ‖t‖| ≤ 1 / 10 ^ 11 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have pos : 0 < ‖t‖ := by nlinarith
    refine ⟨‖t‖⁻¹ • t, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne'], fun m => ?_⟩
    have tm : |t m| ≤ ‖t‖ := by simpa using PiLp.norm_apply_le t m
    have e : (‖t‖⁻¹ • t) m - (co T i m : ℝ) / 10 ^ 12 = (1 - ‖t‖) * (t m / ‖t‖) := by
      show ‖t‖⁻¹ * t m - t m = _
      field_simp
    rw [e, abs_mul, abs_div, abs_of_pos pos]
    calc _ ≤ 1 / 10 ^ 11 * 1 := mul_le_mul b ((div_le_one pos).mpr tm) (by positivity) (by positivity)
      _ = _ := mul_one _
  choose X h1 h2 using key
  exact ⟨X, h1, h2⟩

/-! ## the entry from a box of a chain -/

theorem startLo_sound {cn cd g : ℤ} {f : ℕ} {d : Iv} (hd : 0 < cd) (hn : cn < cd) (h : startLo cn cd g f d = true) {p x : ℝ}
    (k : CertK.InF f (xc ((cn : ℝ) / cd) p)) (hx : |x - (g : ℝ) / 10 ^ 24| ≤ 61 / 10 ^ 12) : (d.lo : ℝ) ≤ (p - x) * u := by
  simp only [startLo, Bool.and_eq_true, Bool.not_eq_true', le_iff] at h
  obtain ⟨ne, a⟩ := h
  have k2 := k.2.resolve_left (fun e => by rw [e] at ne; exact absurd ne (by decide))
  clear ne k
  generalize f / 4096 = hi at a k2
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have hn' : (0 : ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast hn
                                     linarith
  have e : xc ((cn : ℝ) / cd) p = (cn - cd * p) / (cd - cn) := by unfold xc; field_simp
  rw [e] at k2
  have k2' : 1024 * (cn - cd * p) ≤ (hi : ℝ) * (cd - cn) := by rw [← mul_div_assoc, div_le_iff₀ hn'] at k2; exact k2
  have a' : (d.lo : ℝ) * (1024 * cd * (1000000000000 * 1000000000000)) ≤
      ((1024 * cn - (cd - cn) * (hi : ℝ)) * (1000000000000 * 1000000000000) - (g + 61 * 1000000000000) * (1024 * cd)) * u := by
    rw [← sc_u]; unfold e12 at a; exact_mod_cast a
  have hx := abs_le.mp hx
  have up : (0:ℝ) < u := by unfold u; norm_num
  have w : (0:ℝ) < 1024 * cd * (1000000000000 * 1000000000000) := by positivity
  have c0 : (0:ℝ) < 1024 * cd := by positivity
  have x1 : x * (1000000000000 * 1000000000000) ≤ g + 61 * 1000000000000 := by linarith [hx.2]
  refine le_of_mul_le_mul_right (a'.trans ?_) w
  calc _ ≤ ((1024 * cd * p) * (1000000000000 * 1000000000000) - x * (1000000000000 * 1000000000000) * (1024 * cd)) * u := by
        refine mul_le_mul_of_nonneg_right (sub_le_sub ?_ (mul_le_mul_of_nonneg_right x1 c0.le)) up.le
        exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    _ = _ := by ring

theorem startHi_sound {cn cd g : ℤ} {f : ℕ} {d : Iv} (hd : 0 < cd) (hn : cn < cd) (h : startHi cn cd g f d = true) {p x : ℝ}
    (k : CertK.InF f (xc ((cn : ℝ) / cd) p)) (hx : |x - (g : ℝ) / 10 ^ 24| ≤ 61 / 10 ^ 12) : (p - x) * u ≤ d.hi := by
  simp only [startHi, le_iff] at h
  have k1 := k.1
  clear k
  generalize f % 4096 = lo at h k1
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have hn' : (0 : ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast hn
                                     linarith
  have e : xc ((cn : ℝ) / cd) p = (cn - cd * p) / (cd - cn) := by unfold xc; field_simp
  rw [e] at k1
  have k1' : (lo : ℝ) * (cd - cn) ≤ 1024 * (cn - cd * p) := by rw [← mul_div_assoc, le_div_iff₀ hn'] at k1; exact k1
  have b' : ((1024 * cn - (cd - cn) * (lo : ℝ)) * (1000000000000 * 1000000000000) - (g - 61 * 1000000000000) * (1024 * cd)) * u ≤
      (d.hi : ℝ) * (1024 * cd * (1000000000000 * 1000000000000)) := by
    rw [← sc_u]; unfold e12 at h; exact_mod_cast h
  have hx := abs_le.mp hx
  have up : (0:ℝ) < u := by unfold u; norm_num
  have w : (0:ℝ) < 1024 * cd * (1000000000000 * 1000000000000) := by positivity
  have c0 : (0:ℝ) < 1024 * cd := by positivity
  have x2 : g - 61 * 1000000000000 ≤ x * (1000000000000 * 1000000000000) := by linarith [hx.1]
  refine le_of_mul_le_mul_right (le_trans ?_ b') w
  calc _ = ((1024 * cd * p) * (1000000000000 * 1000000000000) - x * (1000000000000 * 1000000000000) * (1024 * cd)) * u := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (sub_le_sub ?_ (mul_le_mul_of_nonneg_right x2 c0.le)) up.le
        exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num)

theorem startCap_sound {ch cd g : ℤ} {d : Iv} (hd : 0 < cd) (h : startCap ch cd g d = true) {p x : ℝ} (k : p ≤ (ch : ℝ) / cd) (hx : |x - (g : ℝ) / 10 ^ 24| ≤ 61 / 10 ^ 12) :
    (p - x) * u ≤ d.hi := by
  simp only [startCap, le_iff] at h
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have b' : (ch * (1000000000000 * 1000000000000) - (g - 61 * 1000000000000) * cd) * u ≤ (d.hi : ℝ) * (cd * (1000000000000 * 1000000000000)) := by
    rw [← sc_u]; unfold e12 at h; exact_mod_cast h
  have hx := abs_le.mp hx
  have x2 : g - 61 * 1000000000000 ≤ x * (1000000000000 * 1000000000000) := by linarith [hx.1]
  have up : (0:ℝ) < u := by unfold u; norm_num
  have w : (0:ℝ) < cd * (1000000000000 * 1000000000000) := by positivity
  rw [le_div_iff₀ hd'] at k
  refine le_of_mul_le_mul_right (le_trans ?_ b') w
  calc _ = ((p * cd) * (1000000000000 * 1000000000000) - x * (1000000000000 * 1000000000000) * cd) * u := by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (sub_le_sub ?_ (mul_le_mul_of_nonneg_right x2 hd'.le)) up.le
        exact mul_le_mul_of_nonneg_right k (by norm_num)

variable {N : ℕ} {c0 c1 : ℝ} {t : List (Triple N)}

/-- the box `X` of a chain, with the labels `ρ`, lies in the start state; the triangulation is that of the frame; no product is larger than `ch / cd'` -/
def enter (t : List (Triple N)) (E : List (Fin N × Fin N)) (M : List (Triple N)) (cn cd ch cd' : ℤ) (T : List (List Int)) (ρ : Fin N → Fin N) (X : ℕ) (start : List Iv) : Bool :=
  decide (0 < cd ∧ cn < cd ∧ 0 < cd') && decide (Function.Injective ρ) &&
  ((M.all fun f => CertK.rotB t (ρ f.1) (ρ f.2.1) (ρ f.2.2)) || (M.all fun f => CertK.rotB t (ρ f.2.1) (ρ f.1) (ρ f.2.2))) &&
  decide (E.length = start.length) && (E.zip start).all fun q => CertK.sideB t (ρ q.1.1) (ρ q.1.2) &&
    startLo cn cd (gr T q.1.1 q.1.2) (CertK.fld X (CertK.ix (ρ q.1.1) (ρ q.1.2))) q.2 &&
    (startCap ch cd' (gr T q.1.1 q.1.2) q.2 || startHi cn cd (gr T q.1.1 q.1.2) (CertK.fld X (CertK.ix (ρ q.1.1) (ρ q.1.2))) q.2) && decide (q.1.1 ≠ q.1.2)

theorem enter_sound {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd ch cd' : ℤ} {T : List (List Int)} {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv}
    (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd') (h : enter t E M cn cd ch cd' T ρ B start = true) {X Y : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT T X) {σ : Equiv.Perm (Fin N)}
    (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ τ : Equiv.Perm (Fin N), Rt (ex X) (ex (Y ∘ τ)) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) start ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 ((Y ∘ τ) f.1) ((Y ∘ τ) f.2.1) ((Y ∘ τ) f.2.2) := by
  unfold enter at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, len⟩, h4⟩ := h
  obtain ⟨hd, hn, hd'⟩ := of_decide_eq_true h1
  have inj : Function.Injective ρ := of_decide_eq_true h2
  have len := of_decide_eq_true len
  obtain ⟨A, R, g, r, m, S, I⟩ := k
  refine ⟨(Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)).trans σ, ?_, ?_⟩
  · unfold Rt
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_iff_zip.mpr ⟨len, fun {e d} he => ?_⟩
    obtain ⟨⟨⟨a, b⟩, b'⟩, ne⟩ := h4 _ he
    have := CertK.sideB_in I a
    rw [hc] at this
    have g := gr_sound hT hX e.1 e.2
    have q : (⟪Y (σ (ρ e.1)), Y (σ (ρ e.2))⟫ - ⟪X e.1, X e.2⟫) * u ≤ d.hi := by
      rcases b' with b' | b'
      · refine startCap_sound hd' b' ?_ g
        rw [← hc']
        exact s.2 _ _ fun e => of_decide_eq_true ne (inj (σ.injective e))
      · exact startHi_sound hd hn b' this g
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    exact ⟨startLo_sound hd hn b this g, q⟩
  · obtain ⟨e, he, o⟩ := m.ori
    rcases h3 with h3 | h3
    · refine ⟨e, he, fun f hf => ?_⟩
      have k := CertK.rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this; exact this
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, fun f hf => ?_⟩
      have k := CertK.rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this
      show 0 < -e * det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2)))
      have q : det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2))) = - det3 (Y (σ (ρ f.2.1))) (Y (σ (ρ f.1))) (Y (σ (ρ f.2.2))) := by unfold det3; ring
      rw [q]; linarith

theorem void_sound {X Y : ℕ → V} : ∀ {st : List Iv} {E : List (ℕ × ℕ)}, void st = true → Rt X Y E st → False
  | [], _, h, _ => by simp [void] at h
  | d :: l, _, h, r => by
    cases r with
    | cons r1 r2 =>
    unfold void at h
    split at h
    · next g =>
      rw [lt_iff] at g
      have : (d.hi : ℝ) < d.lo := by exact_mod_cast g
      linarith only [this, r1.1, r1.2]
    · exact void_sound h r2

/-- the lists of a frame with `Fin N` -/
structure Frame.Is (F : Frame) (E : List (Fin N × Fin N)) (M : List (Triple N)) : Prop where
  N : F.N = N
  ok : F.ok = true
  unit : unitOk F.T F.N = true
  E : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = F.E
  M : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = F.M

theorem Frame.Is.leaf {F : Frame} {E : List (Fin N × Fin N)} {M : List (Triple N)} (i : F.Is E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) {fin : List Iv → Bool} (g : F.Goes start fin) {Y : Fin N → V}
    {σ : Equiv.Perm (Fin N)} (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ (X : Fin N → V) (τ : Equiv.Perm (Fin N)) (st : List Iv), (∀ i, ‖X i‖ = 1) ∧ NearT F.T X ∧
      (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 ((Y ∘ τ) f.1) ((Y ∘ τ) f.2.1) ((Y ∘ τ) f.2.2)) ∧ fin st = true ∧
      Rt (ex X) (ex (Y ∘ τ)) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) st := by
  obtain ⟨hN, ok, un, hE, hM⟩ := i
  subst hN
  obtain ⟨X, hX, hT⟩ := exists_unit un
  obtain ⟨τ, a, e, he, o⟩ := enter_sound hc hc' h hX hT s k
  rw [hE] at a
  obtain ⟨st, f, q⟩ := g hX hT (Y := Y ∘ τ) (fun i => s.1 _) hE hM he o a
  exact ⟨X, τ, st, hX, hT, ⟨e, he, o⟩, f, by rw [hE]; exact q⟩

/-- **The box is empty.** -/
theorem Frame.Is.dead {F : Frame} {E : List (Fin N × Fin N)} {M : List (Triple N)} (i : F.Is E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) (g : F.Goes start void) (Y : Fin N → V) (σ : Equiv.Perm (Fin N))
    (s : Sep c1 Y) : ¬ CertK.Rz c0 t B Y σ := fun k => by
  obtain ⟨X, τ, st, _, _, _, f, r⟩ := i.leaf hc hc' h g s k
  exact void_sound f r

theorem fin_arith {p q dl dh y x z : ℝ} (q0 : 0 < q) (b1 : -(p * 1000000000000 - 61 * q) * u ≤ dl * (q * 1000000000000))
    (b2 : dh * (q * 1000000000000) ≤ (p * 1000000000000 - 61 * q) * u) (w1 : dl ≤ (y - x) * u) (w2 : (y - x) * u ≤ dh) (g : |x - z| ≤ 61 / 10 ^ 12) : |y - z| ≤ p / q := by
  have g' := abs_le.mp g
  have w0 : (0:ℝ) < q * 1000000000000 := by positivity
  have up : (0:ℝ) < u := by unfold u; norm_num
  have a1 : -(p * 1000000000000 - 61 * q) ≤ (y - x) * (q * 1000000000000) := by
    refine le_of_mul_le_mul_right (b1.trans ((mul_le_mul_of_nonneg_right w1 w0.le).trans (le_of_eq ?_))) up
    ring
  have a2 : (y - x) * (q * 1000000000000) ≤ p * 1000000000000 - 61 * q := by
    refine le_of_mul_le_mul_right (le_trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right w2 w0.le)) b2) up
    ring
  have g1 := mul_le_mul_of_nonneg_right g'.1 w0.le
  have g2 := mul_le_mul_of_nonneg_right g'.2 w0.le
  have c1 : (61 / 10 ^ 12 : ℝ) * (q * 1000000000000) = 61 * q := by ring
  rw [abs_le, ← neg_div, div_le_iff₀ q0, le_div_iff₀ q0]
  constructor <;> nlinarith only [a1, a2, g1, g2, c1]

theorem finB_sound {p q : ℕ} {l : List Iv} (h : finB p q l = true) {d : Iv} (m : d ∈ l) :
    -((p : ℝ) * 1000000000000 - 61 * q) * u ≤ d.lo * (q * 1000000000000) ∧ (d.hi : ℝ) * (q * 1000000000000) ≤ ((p : ℝ) * 1000000000000 - 61 * q) * u := by
  have b := (all_iff.mp h) d m
  simp only [Bool.and_eq_true, le_iff] at b
  obtain ⟨a, b⟩ := b
  have a' : (((-(p * e12 - 61 * q) * sc : Int)) : ℝ) ≤ ((d.lo * (q * e12) : Int) : ℝ) := Int.cast_le.mpr a
  have b' : (((d.hi * (q * e12) : Int)) : ℝ) ≤ (((p * e12 - 61 * q) * sc : Int) : ℝ) := Int.cast_le.mpr b
  have e : ((e12 : Int) : ℝ) = 1000000000000 := by unfold e12; norm_num
  push_cast at a' b'
  rw [e, sc_u] at a' b'
  exact ⟨a', b'⟩

theorem finM_sound {p q : ℕ} : ∀ {m : List Bool} {l : List Iv}, finM p q m l = true → ∀ (i : ℕ) (_ : i < m.length) (h' : i < l.length), m[i] = true →
    -((p : ℝ) * 1000000000000 - 61 * q) * u ≤ l[i].lo * (q * 1000000000000) ∧ (l[i].hi : ℝ) * (q * 1000000000000) ≤ ((p : ℝ) * 1000000000000 - 61 * q) * u
  | b :: m, d :: l, h, 0, _, _, e => by
    simp only [List.getElem_cons_zero] at e
    subst e
    simp only [finM, Bool.and_eq_true] at h
    exact finB_sound (l := [d]) (by simp only [finB, all, Bool.and_true, Bool.and_eq_true]; exact h.1) (List.mem_singleton.mpr rfl)
  | b :: m, d :: l, h, i + 1, h1, h2, e => by
    simp only [finM, Bool.and_eq_true] at h
    exact finM_sound h.2 i (by simpa using h1) (by simpa using h2) (by simpa using e)

/-- the edges `E'` occur in `E` with a mark -/
def marks (E' E : List (Fin N × Fin N)) (m : List Bool) : Bool := decide (m.length = E.length) && E'.all fun e => (E.zip m).any fun q => decide (q = (e, true))

/-- **The box leads to the neighbourhood of the centre**, for a part `E'`, `M'` of the edges and faces. -/
theorem Frame.Is.near {F : Frame} {E E' : List (Fin N × Fin N)} {M M' : List (Triple N)} (i : F.Is E M) {cn cd ch cd' : ℤ} (hc : c0 = (cn : ℝ) / cd) (hc' : c1 = (ch : ℝ) / cd')
    {ρ : Fin N → Fin N} {B : ℕ} {start : List Iv} (h : enter t E M cn cd ch cd' F.T ρ B start = true) {p q : ℕ} (q0 : 0 < q) {m : List Bool} (g : F.Goes start (finM p q m))
    (hE : marks E' E m = true) (hM : ∀ f ∈ M', f ∈ M) {pr : Fin N → Fin N → ℝ} (hp : ∀ i j, pr i j = (gr F.T i j : ℝ) / 10 ^ 24) {dd : ℝ} (hd : dd = (p : ℝ) / q)
    (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (s : Sep c1 Y) (k : CertK.Rz c0 t B Y σ) : ∃ τ : Equiv.Perm (Fin N), Near E' M' pr dd (Y ∘ τ) := by
  obtain ⟨X, τ, st, hX, hT, ⟨e, he, o⟩, f, r⟩ := i.leaf hc hc' h g s k
  refine ⟨τ, fun e he => ?_, e, he, fun f hf => o f (hM f hf)⟩
  simp only [marks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at hE
  obtain ⟨len, hE⟩ := hE
  obtain ⟨x, hx, rfl⟩ := hE e he
  unfold Rt at r
  rw [List.forall₂_map_left_iff] at r
  obtain ⟨n, hn, hh⟩ := List.getElem_of_mem hx
  rw [List.length_zip] at hn
  rw [List.getElem_zip, Prod.mk.injEq] at hh
  obtain ⟨rfl, hm⟩ := hh
  have n1 : n < E.length := by omega
  have hn' : n < st.length := by rw [← r.length_eq]; exact n1
  have w := (List.forall₂_iff_get.mp r).2 n n1 hn'
  have b := finM_sound f n (by omega) hn' hm
  simp only [List.get_eq_getElem] at w
  unfold In Loc.K.del ip at w
  rw [ex_val, ex_val, ex_val, ex_val] at w
  have qp : (0:ℝ) < q := by exact_mod_cast q0
  rw [hp, hd]
  exact fin_arith qp b.1 b.2 w.1 w.2 (gr_sound hT hX E[n].1 E[n].2)

/-- `near_of_into` of `Tammes/MainTree.lean` with any proof for the last boxes -/
theorem near_of_into' {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {del : ℝ} {B : ℕ} {Xs : List ℕ} (h1 : c0 < 1)
    (same : CertK.Same M t) (h : CertK.rootOK N B = true) (i : CertK.Into c0 t B Xs)
    {c : ℝ} (cc : c ≤ c0) (last : ∀ B' ∈ Xs, ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c Y → CertK.Rz c0 t B' Y σ → ∃ τ : Equiv.Perm (Fin N), Near E M p del (Y ∘ τ)) :
    SNear c0 c E M p del := fun Y _ _ _ _ s r m S => by
  obtain ⟨σ', k⟩ := same.start h1 h (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := i Y σ' (s.mono cc) k
  exact last B' hB Y σ'' s k

/-- the same with a list of references -/
theorem nears_of_into' {E : List (Fin N × Fin N)} {M : List (Triple N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} {B : ℕ} {Xs : List ℕ} (h1 : c0 < 1)
    (same : CertK.Same M t) (h : CertK.rootOK N B = true) (i : CertK.Into c0 t B Xs)
    {c : ℝ} (cc : c ≤ c0) (last : ∀ B' ∈ Xs, ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c Y → CertK.Rz c0 t B' Y σ → ∃ τ : Equiv.Perm (Fin N), ∃ p ∈ ps, Near E M p del (Y ∘ τ)) :
    SNears c0 c E M ps del := fun Y _ _ _ _ s r m S => by
  obtain ⟨σ', k⟩ := same.start h1 h (s.mono cc) r m S
  obtain ⟨B', hB, σ'', k⟩ := i Y σ' (s.mono cc) k
  exact last B' hB Y σ'' s k

end Tammes.Loc.K

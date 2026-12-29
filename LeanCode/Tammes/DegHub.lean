import Tammes.DegMix

/-! # Prices of tiles around one marked vertex

Every vertex has a colour `κ v` between 4 and 7 (the degree, or any other number). Labels: `k0` for the marked vertex `C` (its degree), `10 + κ v` for its neighbours,
`κ v` for the other vertices. `PricesHub`: for every colouring three times the sum of `V` over the vertices is at most the sum of `M` over the tiles (every tile three times, as
a sum over darts). For a vertex of degree 8 (every 3-cycle is a tile) and for a vertex of degree 3. -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

open Classical in
/-- the labels -/
noncomputable def hubLab (T : Atlas N) (C : Fin N) (k0 : ℕ) (κ : Fin N → ℕ) (v : Fin N) : ℕ := if v = C then k0 else if T.edge C v then 10 + κ v else κ v

/-- `L`: the labels that may occur outside `C` -/
def PricesHub (T : Atlas N) (C : Fin N) (k0 : ℕ) (L : List ℕ) (V : ℕ → ℤ) (M : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∀ κ : Fin N → ℕ, (∀ v, v ≠ C → κ v < 10 ∧ hubLab T C k0 κ v ∈ L) →
    3 * ∑ v, V (hubLab T C k0 κ v) ≤ ∑ x, ∑ u ∈ T.nbr x, M (hubLab T C k0 κ x) (hubLab T C k0 κ u) (hubLab T C k0 κ (T.turn x u))

/-- it is enough to know a symmetric statement about three numbers for `i ≤ j ≤ k` -/
theorem of_sorted3 {Q : ℕ → ℕ → ℕ → Prop} (rot : ∀ i j k, Q i j k → Q j k i) (swap : ∀ i j k, Q i j k → Q k j i) (h : ∀ i j k, i ≤ j → j ≤ k → Q i j k) (i j k : ℕ) :
    Q i j k := by
  rcases le_total i j with a1 | a1 <;> rcases le_total j k with a2 | a2 <;> rcases le_total i k with a3 | a3
  · exact h i j k a1 a2
  · exact h i j k a1 a2
  · exact swap _ _ _ (rot _ _ _ (h i k j a3 a2))
  · exact rot _ _ _ (h k i j a3 a1)
  · exact swap _ _ _ (rot _ _ _ (rot _ _ _ (h j i k a1 a3)))
  · exact rot _ _ _ (rot _ _ _ (h j k i a2 a3))
  · exact swap _ _ _ (h k j i a2 a1)
  · exact swap _ _ _ (h k j i a2 a1)

namespace Hub
/-- weights from lists: `(label, w)`; `(32 i + j, n, q, b)` for `i ≤ j` -/
def of (w : List (ℕ × ℤ)) (e : List (ℕ × ℕ × ℕ × ℤ)) : Hub where
  w i := (w.lookup i).getD 0
  n i j := (((e.lookup (32 * min i j + max i j)).getD (0, 0, 0)).1 : ℕ)
  q i j := (((e.lookup (32 * min i j + max i j)).getD (0, 0, 0)).2.1 : ℕ)
  b i j := ((e.lookup (32 * min i j + max i j)).getD (0, 0, 0)).2.2
  nc i := Nat.ble 10 i
theorem of_sym (w : List (ℕ × ℤ)) (e : List (ℕ × ℕ × ℕ × ℤ)) : (of w e).Sym where
  n i j := by simp only [of, min_comm i j, max_comm i j]
  q i j := by simp only [of, min_comm i j, max_comm i j]
  b i j := by simp only [of, min_comm i j, max_comm i j]
  n0 _ _ := Int.natCast_nonneg _
  q0 _ _ := Int.natCast_nonneg _

variable (D : Hub) (M : ℕ → ℕ → ℕ → ℤ)
def row (e : ℤ) (i j k : ℕ) : Row := (D.sd e i j, D.sd e j k, D.sd e k i, M i j k)
/-- the tiles of the marked vertex, then the others; `L`: the labels of the vertices that are not marked -/
def rows (k0 : ℕ) (L : List ℕ) : List Row :=
  (L.flatMap fun i => L.filterMap fun j => if (Nat.ble i j && Nat.ble 10 i) = true then some (D.row M 1 k0 i j) else none) ++
  L.flatMap fun i => if Nat.ble 10 i = true then [] else L.flatMap fun j => L.filterMap fun k => if (Nat.ble i j && Nat.ble j k) = true then some (D.row M (-1) i j k) else none
/-- `2 π 2¹⁶ · 10²⁰`, from above -/
abbrev piTop : ℤ := 131072 * 314159265358979323847
/-- `M` is symmetric on the labels that occur, `V` a lower bound for the weights -/
def symOK (V : ℕ → ℤ) (k0 : ℕ) (L : List ℕ) : Bool :=
  (k0 :: L).all fun i => (decide (D.w i ≤ 0 ∧ V i * 10 ^ 20 ≤ D.w i * piTop)) && (k0 :: L).all fun j => (k0 :: L).all fun k => decide (M j k i = M i j k ∧ M k j i = M i j k)

variable {D M}
theorem prices (nc : D.nc = fun i => Nat.ble 10 i) (S : D.Sym) (r : T.Regular) (H : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {V : ℕ → ℤ} {L : List ℕ} {C : Fin N}
    {k0 : ℕ} (k10 : k0 < 10)
    (rim : ∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C) (three : ∀ x u y, T.Tri x u y → ¬ (T.edge C x ∧ T.edge C u ∧ T.edge C y))
    (ok : D.symOK M V k0 L = true) (rows : ∀ w ∈ D.rows M k0 L, Holds c0 w) : PricesHub T C k0 L V M := by
  intro κ hκ
  have d10 : ∀ v, v ≠ C → κ v < 10 := fun v hv => (hκ v hv).1
  have lab : ∀ v, v ≠ C → hubLab T C k0 κ v ∈ L := fun v hv => (hκ v hv).2
  have lC : hubLab T C k0 κ C = k0 := by rw [hubLab, if_pos rfl]
  have mem v : hubLab T C k0 κ v ∈ k0 :: L := by
    by_cases h : v = C
    · rw [h, lC]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lab v h)
  have ge {v : Fin N} : 10 ≤ hubLab T C k0 κ v ↔ T.edge C v := by
    unfold hubLab
    by_cases h : v = C
    · rw [if_pos h, h]; exact ⟨fun a => absurd k10 (not_lt.mpr a), fun e => absurd rfl (r.ne e)⟩
    · rw [if_neg h]; split_ifs with e
      · exact ⟨fun _ => e, fun _ => by omega⟩
      · exact ⟨fun a => absurd (d10 v h) (not_lt.mpr a), fun a => absurd a e⟩
  have F : D.Fit T C (hubLab T C k0 κ) := ⟨fun v => by rw [nc]; exact Iff.trans (by rw [Nat.ble_eq]) ge, rim⟩
  simp only [symOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  have Ms {i j k : ℕ} (a : i ∈ k0 :: L) (b : j ∈ k0 :: L) (c : k ∈ k0 :: L) : M j k i = M i j k ∧ M k j i = M i j k := (ok i a).2 j b k c
  have t : D.Tiles T c0 C (hubLab T C k0 κ) (fun x u y => M (hubLab T C k0 κ x) (hubLab T C k0 κ u) (hubLab T C k0 κ y)) := by
    refine ⟨fun u y t => ?_, fun x u y t hx hu hy => ?_⟩
    · have q : ∀ i ∈ L, ∀ j ∈ L, 10 ≤ i → i ≤ j → Holds c0 (D.row M 1 k0 i j) := fun i hi j hj a b => rows _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, hi, List.mem_filterMap.mpr ⟨j, hj, by rw [if_pos]; rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr b, Nat.ble_eq.mpr a⟩⟩⟩))
      have mu := lab u (r.ne t.xu).symm
      have my := lab y (r.ne t.yx)
      have gu := ge.mpr t.xu
      have gy := ge.mpr (r.rev t.yx)
      show TileBound c0 _ _ _ (M (hubLab T C k0 κ C) _ _)
      rw [lC]
      rcases le_total (hubLab T C k0 κ u) (hubLab T C k0 κ y) with a | a
      · exact q _ mu _ my gu a
      · have b := TileBound.rot' (TileBound.swap' (q _ my _ mu gy a))
        have m := (Ms (List.mem_cons_self (a := k0) (l := L)) (List.mem_cons_of_mem _ mu) (List.mem_cons_of_mem _ my))
        simp only [row] at b
        rw [sd_symm S 1 (hubLab T C k0 κ y) (hubLab T C k0 κ u), sd_symm S 1 k0 (hubLab T C k0 κ y), sd_symm S 1 (hubLab T C k0 κ u) k0] at b
        have m' : M k0 (hubLab T C k0 κ y) (hubLab T C k0 κ u) = M k0 (hubLab T C k0 κ u) (hubLab T C k0 κ y) := by
          have m2 := Ms (List.mem_cons_of_mem k0 mu) (List.mem_cons_of_mem _ my) (List.mem_cons_self (a := k0) (l := L))
          rw [← m.1, m2.2]
        rw [m'] at b
        exact TileBound.rot' (TileBound.rot' b)
    · let Q : ℕ → ℕ → ℕ → Prop := fun i j k => i ∈ L → j ∈ L → k ∈ L → ¬ (10 ≤ i ∧ 10 ≤ j ∧ 10 ≤ k) →
        TileBound c0 (D.sd (-1) i j) (D.sd (-1) j k) (D.sd (-1) k i) (M i j k)
      have c {i} (h : i ∈ L) : i ∈ k0 :: L := List.mem_cons_of_mem _ h
      refine of_sorted3 (Q := Q) (fun i j k h a b d n => ?_) (fun i j k h a b d n => ?_) (fun i j k ij jk a b d n => ?_) _ _ _ (lab x hx) (lab u hu) (lab y hy) ?_
      · rw [(Ms (c d) (c a) (c b)).1]; exact TileBound.rot' (h d a b (fun e => n ⟨e.2.1, e.2.2, e.1⟩))
      · have := TileBound.rot' (TileBound.swap' (h d b a (fun e => n ⟨e.2.2, e.2.1, e.1⟩)))
        rw [(Ms (c d) (c b) (c a)).2, sd_symm S (-1) k j, sd_symm S (-1) j i, sd_symm S (-1) i k]
        exact this
      · refine rows (D.row M (-1) i j k) (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, a, ?_⟩))
        rw [if_neg fun e => n (by have := Nat.ble_eq.mp e; omega)]
        exact List.mem_flatMap.mpr ⟨j, b, List.mem_filterMap.mpr ⟨k, d, by rw [if_pos]; rw [Bool.and_eq_true]; exact ⟨Nat.ble_eq.mpr ij, Nat.ble_eq.mpr jk⟩⟩⟩
      · exact fun e => three x u y t ⟨ge.mp e.1, ge.mp e.2.1, ge.mp e.2.2⟩
  have a := Hub.sum_tiles r H s h1 S F t (fun x u y _ => (Ms (mem x) (mem u) (mem y)).1)
  have b : ((∑ v, V (hubLab T C k0 κ v) : ℤ) : ℝ) ≤ 2 * Real.pi * 2 ^ 16 * ((∑ v, D.w (hubLab T C k0 κ v) : ℤ) : ℝ) := by
    push_cast; rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have h := (ok _ (mem v)).1
    have f : (V (hubLab T C k0 κ v) : ℝ) * 10 ^ 20 ≤ D.w (hubLab T C k0 κ v) * piTop := by exact_mod_cast h.2
    have w0 : (D.w (hubLab T C k0 κ v) : ℝ) ≤ 0 := by exact_mod_cast h.1
    have p := Real.pi_lt_d20
    unfold piTop at f; push_cast at f
    nlinarith
  have c : (3 : ℝ) * ((∑ v, V (hubLab T C k0 κ v) : ℤ) : ℝ) ≤ _ := (mul_le_mul_of_nonneg_left b (by norm_num)).trans a
  exact_mod_cast c

/-- **Prices around a vertex of degree `k0 ≥ 4`**, if every 3-cycle is a tile -/
theorem prices_clique (nc : D.nc = fun i => Nat.ble 10 i) (S : D.Sym) (r : T.Regular) (H : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) {V : ℕ → ℤ} {L : List ℕ} {C : Fin N}
    {k0 : ℕ} (k10 : k0 < 10) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (ok : D.symOK M V k0 L = true) (rows : ∀ w ∈ D.rows M k0 L, Holds c0 w) : PricesHub T C k0 L V M := by
  have rim : ∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C := fun x u a b e => by
    rcases cl C x u a e (r.rev b) with t | t
    · exact Or.inl t.b.next
    · exact Or.inr t.a.next
  refine prices nc S r H s h1 k10 rim (fun x u y t e => ?_) ok rows
  have a := (rim x u e.1 e.2.1 t.xu).resolve_left (by rw [t.a.next]; exact (r.ne e.2.2).symm)
  have b := (rim u y e.2.1 e.2.2 t.uy).resolve_left (by rw [t.b.next]; exact (r.ne e.1).symm)
  have := r.two_rims t a b
  have := d4 u
  omega

/-- **Prices around a vertex of degree 3** -/
theorem prices_three (nc : D.nc = fun i => Nat.ble 10 i) (S : D.Sym) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (hN : 5 ≤ N) {V : ℕ → ℤ} {L : List ℕ} {C : Fin N}
    (h3 : (T.nbr C).card = 3) (ok : D.symOK M V 3 L = true) (rows : ∀ w ∈ D.rows M 3 L, Holds c0 w) : PricesHub T C 3 L V M := by
  have r := H.sphere.toRegular
  have rim : ∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C := fun x u a b e => r.rim_three h3 a b e
  refine prices nc S r H.toMetric s h1 (by norm_num) rim (fun x u y t e => ?_) ok rows
  exact H.one_rim hN h3 t ⟨(rim x u e.1 e.2.1 t.xu).resolve_left (by rw [t.a.next]; exact (r.ne e.2.2).symm),
    (rim u y e.2.1 e.2.2 t.uy).resolve_left (by rw [t.b.next]; exact (r.ne e.1).symm)⟩
end Hub

/-! ### One packed number for `M`, one for `V` -/
/-- 0 to 3 for the labels 4 to 7, 4 to 7 for the labels 14 to 17, 8 for the marked vertex -/
def hubIx (k0 i : ℕ) : ℕ := cond (Nat.beq i k0) 8 (cond (Nat.ble 10 i) (i - 10) (i - 4))
def hubM (k0 F i j k : ℕ) : ℤ := -((F >>> (32 * (81 * hubIx k0 i + 9 * hubIx k0 j + hubIx k0 k)) % 2 ^ 32 : ℕ) : ℤ)
def hubV (k0 G i : ℕ) : ℤ := -((G >>> (32 * hubIx k0 i) % 2 ^ 32 : ℕ) : ℤ)

theorem hubLab_mem {C : Fin N} {k0 : ℕ} {κ : Fin N → ℕ} (h : ∀ v, 4 ≤ κ v ∧ κ v ≤ 7) (v : Fin N) (hv : v ≠ C) :
    κ v < 10 ∧ hubLab T C k0 κ v ∈ [4, 5, 6, 7, 14, 15, 16, 17] := by
  have := h v
  simp only [hubLab, if_neg hv, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> omega

theorem hubLab_mem5 {C : Fin N} {k0 : ℕ} {κ : Fin N → ℕ} (h : ∀ v, 4 ≤ κ v ∧ κ v ≤ 7) (h5 : ∀ v, T.edge C v → 5 ≤ κ v) (v : Fin N) (hv : v ≠ C) :
    κ v < 10 ∧ hubLab T C k0 κ v ∈ [4, 5, 6, 7, 15, 16, 17] := by
  have := h v
  simp only [hubLab, if_neg hv, List.mem_cons, List.not_mem_nil, or_false]
  split_ifs with e
  · have := h5 v e; omega
  · omega

end Tammes

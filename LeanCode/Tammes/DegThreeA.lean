import Tammes.DegThree

/-! # Degree 3: no neighbour of degree 4, no vertex of degree 8 elsewhere -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-! ## A neighbour of degree 4 -/

/-- 0 the vertex `C` of degree 3, 1 its neighbour `P`, 2 the other neighbours of `C`, 3 the other neighbours of `P`, 4 the rest -/
def okh4 (i j : ℕ) : Bool := (i == 1 && j == 2) || (i == 2 && j == 1) || (i == 2 && j == 2)
def oko4 (i j k : ℕ) : Bool := ((i == 1 || j == 1 || k == 1) && i + j + k == 6 && i * j * k == 6) || (Nat.ble 2 i && Nat.ble 2 j && Nat.ble 2 k && !(i == 2 && j == 2 && k == 2))

theorem no_three_four (D : Hub) (S : D.Sym) (nc : ∀ i, D.nc i = (i == 1 || i == 2)) {p : ℕ → ℤ} {B : ℕ → ℕ → ℤ} (Bs : ∀ i j, B i j = B j i) (h1 : c0 < 1) (hN : 5 ≤ N)
    (rows : ∀ w ∈ D.list p B (fun _ _ => 0) [1, 2, 3, 4] okh4 oko4, Holds c0 w)
    (num : (D.w 2 = 0 ∧ D.w 3 = 0 ∧ D.w 4 = 0) ∧ (p 2 = 0 ∧ p 3 = 0 ∧ p 4 = 0) ∧ 0 ≤ D.w 0 + D.w 1 ∧ (3 * p 0 + 4 * p 1) * 10 ^ 6 < (D.w 0 + D.w 1) * 411774746624)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) {C P : Fin N} (h3 : (T.nbr C).card = 3) (h4 : (T.nbr P).card = 4) : ¬ T.edge C P := by
  classical
  intro e
  have r := H.sphere.toRegular
  have PC : P ≠ C := (r.ne e).symm
  let l : Fin N → ℕ := fun v => if v = C then 0 else if v = P then 1 else if T.edge C v then 2 else if T.edge P v then 3 else 4
  have lC : l C = 0 := by simp only [l, if_true]
  have lP : l P = 1 := by simp only [l, PC, if_true, if_false]
  have l2 {v} (h : T.edge C v) (n : v ≠ P) : l v = 2 := by simp only [l, (r.ne h).symm, n, h, if_true, if_false]
  have F : D.Fit T C l := Hub.fit_three r h3 fun v => by
    rw [nc]
    by_cases a : v = C
    · rw [a, lC]; exact ⟨fun h => by simp at h, fun h => absurd rfl (r.ne h)⟩
    by_cases b : v = P
    · rw [b, lP]; exact ⟨fun _ => e, fun _ => rfl⟩
    by_cases c : T.edge C v
    · rw [l2 c b]; exact ⟨fun _ => c, fun _ => rfl⟩
    · refine ⟨fun h => ?_, fun h => absurd h c⟩
      simp only [l, a, b, c, if_false] at h
      split_ifs at h <;> simp at h
  -- the other two neighbours of `C`
  have t1 := r.corner e
  have t2 := r.corner (r.rev e)
  obtain ⟨nC, ab⟩ := r.nbr_three h3 e
  -- a tile at `P` without `C` has exactly one neighbour of `C`
  have atP : ∀ u y, T.Tri P u y → u ≠ C → y ≠ C → (l u = 2 ∧ l y = 3) ∨ (l u = 3 ∧ l y = 2) := by
    intro u y t hu hy
    have uP := (r.ne t.xu).symm
    have yP := r.ne t.yx
    have three := H.three_link hN h3 t
    by_cases a : T.edge C u
    · have b : ¬ T.edge C y := fun b => three ⟨e, a, b⟩
      exact Or.inl ⟨l2 a uP, by simp only [l, hy, yP, b, r.rev t.yx, if_true, if_false]⟩
    · by_cases b : T.edge C y
      · exact Or.inr ⟨by simp only [l, hu, uP, a, t.xu, if_true, if_false], l2 b yP⟩
      · exfalso
        have sub : ({C, T.turn C P, T.turn P C, u, y} : Finset (Fin N)) ⊆ T.nbr P := fun i hi => by
          simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl
          · exact Hull27.Atlas.mem_nbr.mpr (r.rev e)
          · exact Hull27.Atlas.mem_nbr.mpr t1.uy
          · exact Hull27.Atlas.mem_nbr.mpr (r.rev t2.yx)
          · exact Hull27.Atlas.mem_nbr.mpr t.xu
          · exact Hull27.Atlas.mem_nbr.mpr (r.rev t.yx)
        have ea : T.edge C (T.turn C P) := r.rev t1.yx
        have eb : T.edge C (T.turn P C) := t2.uy
        have c5 : ({C, T.turn C P, T.turn P C, u, y} : Finset (Fin N)).card = 5 := by
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp only [mem_singleton]; exact r.ne t.uy
          · simp only [mem_insert, mem_singleton]; rintro (h | h)
            · exact a (h ▸ eb)
            · exact b (h ▸ eb)
          · simp only [mem_insert, mem_singleton]; rintro (h | h | h)
            · exact ab h
            · exact a (h ▸ ea)
            · exact b (h ▸ ea)
          · simp only [mem_insert, mem_singleton]; rintro (h | h | h | h)
            · exact r.ne ea h
            · exact r.ne eb h
            · exact hu h.symm
            · exact hy h.symm
        have := card_le_card sub
        omega
  have ge2 {v} (h : v ≠ C) (k : v ≠ P) : 2 ≤ l v := by simp only [l, h, k, if_false]; split_ifs <;> omega
  have a := Hub.corners_list r H.toMetric s h1 S F Bs (fun _ => 0) lC (L := [1, 2, 3, 4]) (e := fun _ _ => 0) (okh := okh4) (oko := oko4)
    (fun v hv => by simp only [l, hv, if_false, List.mem_cons, List.not_mem_nil, or_false]; split_ifs <;> omega)
    (fun u y t => ⟨by
      have eu := t.xu
      have ey := r.rev t.yx
      by_cases hu : u = P
      · have hy : y ≠ P := fun h => r.ne t.uy (hu.trans h.symm)
        rw [hu, lP, l2 ey hy]; rfl
      · by_cases hy : y = P
        · rw [hy, lP, l2 eu hu]; rfl
        · rw [l2 eu hu, l2 ey hy]; rfl, rfl⟩)
    (fun x u y t hx hu hy => by
      have xu := r.ne t.xu
      have uy := r.ne t.uy
      have yx := r.ne t.yx
      by_cases a : x = P
      · subst a; rcases atP u y t hu hy with h | h <;> rw [lP, h.1, h.2] <;> rfl
      by_cases b : u = P
      · subst b; rcases atP y x t.rot hy hx with h | h <;> rw [lP, h.1, h.2] <;> rfl
      by_cases c : y = P
      · subst c; rcases atP x u t.rot.rot hx hu with h | h <;> rw [lP, h.1, h.2] <;> rfl
      have n3 : ¬ (l x = 2 ∧ l u = 2 ∧ l y = 2) := fun h => H.three_link hN h3 t
        ⟨(F.nbr x).mp (by rw [nc, h.1]; rfl), (F.nbr u).mp (by rw [nc, h.2.1]; rfl), (F.nbr y).mp (by rw [nc, h.2.2]; rfl)⟩
      unfold oko4
      rw [Bool.or_eq_true]; right
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Nat.ble_eq, ge2 hx a, ge2 hu b, ge2 hy c, true_and]
      tauto)
    rows
  obtain ⟨⟨w2, w3, w4⟩, ⟨p2, p3, p4⟩, w0, lt⟩ := num
  have wv : ∀ v, D.w (l v) = (if v = C then D.w 0 else 0) + if v = P then D.w 1 else 0 := fun v => by
    simp only [l]; split_ifs with h1 h2 <;> simp_all
  have pv : ∀ v, ((T.nbr v).card : ℤ) * p (l v) = (if v = C then 3 * p 0 else 0) + if v = P then 4 * p 1 else 0 := fun v => by
    simp only [l]; split_ifs with h1 h2 <;> simp_all
  simp only [wv, pv, sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_const_zero, add_zero] at a
  have pi := Real.pi_gt_d6
  have b : ((3 * p 0 + 4 * p 1 : ℤ) : ℝ) * 10 ^ 6 < ((D.w 0 + D.w 1 : ℤ) : ℝ) * 411774746624 := by exact_mod_cast lt
  have c : (0 : ℝ) ≤ ((D.w 0 + D.w 1 : ℤ) : ℝ) := by exact_mod_cast w0
  nlinarith

end Tammes

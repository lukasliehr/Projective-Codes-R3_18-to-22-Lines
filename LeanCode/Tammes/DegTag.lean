import Tammes.DegRows

/-! # One marked vertex `z` and labels for the others

Labels: 0 the marked vertex, 1 its neighbours, 2 other vertices of degree below 6, 3 other vertices of degree at least 6. Weights `w`, corner prices `p`, convexity
`n x + q x²` by the labels of the ends of an edge, transfer `b x` at the edges opposite `z`. For more than 16 points, where one weight for all other vertices is too weak. -/

namespace Tammes
open Finset Hull27
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

open Classical in
/-- the label of a vertex -/
noncomputable def lab (T : Atlas N) (z v : Fin N) : ℕ := if v = z then 0 else if T.edge z v then 1 else if (T.nbr v).card < 6 then 2 else 3

theorem lab_z (z : Fin N) : lab T z z = 0 := by simp [lab]
theorem lab_nbr (r : T.Regular) {z v : Fin N} (e : T.edge z v) : lab T z v = 1 := by simp [lab, (r.ne e).symm, e]
theorem lab_range {z v : Fin N} (h : v ≠ z) : 1 ≤ lab T z v ∧ lab T z v ≤ 3 := by
  unfold lab; rw [if_neg h]; split_ifs <;> omega
theorem lab_one {z v : Fin N} (h : lab T z v = 1) : T.edge z v := by
  unfold lab at h; split_ifs at h with a b c <;> first | exact b | omega

theorem phi_add (W n b B R g : ℝ) : phi W n (b + B) R g = phi W n b R g + B := by unfold phi; ring
theorem phi_sub (W n b B R g : ℝ) : phi W n (b - B) R g = phi W n b R g - B := by unfold phi; ring

/-- weights, prices, convexity and transfer by labels -/
structure TagData where
  w : ℕ → ℤ
  p : ℕ → ℤ
  n : ℕ → ℕ → ℤ
  q : ℕ → ℕ → ℤ
  b : ℤ
  /-- a constant part of the transfer -/
  B : ℤ

namespace TagData
variable (D : TagData)
/-- a side of a tile without the marked vertex -/
def sd (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.w i + D.w j, D.n i j, D.q i j, if i = 1 ∧ j = 1 then -D.b else 0)
def bal (i j : ℕ) : ℤ := if i = 1 ∧ j = 1 then D.B else 0
def Hub (c0 : ℝ) : Prop := TileBound c0 (D.w 0 + D.w 1, D.n 0 1, D.q 0 1, 0) (D.w 1 + D.w 1, D.n 1 1, D.q 1 1, D.b) (D.w 1 + D.w 0, D.n 1 0, D.q 1 0, 0) (D.p 0 + 2 * D.p 1 - D.B)
def Ord (c0 : ℝ) (i j k : ℕ) : Prop := TileBound c0 (D.sd i j) (D.sd j k) (D.sd k i) (D.p i + D.p j + D.p k + (D.bal i j + D.bal j k + D.bal k i))

structure Sym : Prop where
  n : ∀ i j, D.n i j = D.n j i
  q : ∀ i j, D.q i j = D.q j i
  n0 : ∀ i j, 0 ≤ D.n i j
  q0 : ∀ i j, 0 ≤ D.q i j

variable {D}
theorem Ord.rot {i j k : ℕ} (h : D.Ord c0 i j k) : D.Ord c0 j k i := by
  have := TileBound.rot' h
  unfold Ord; rwa [show D.p j + D.p k + D.p i + (D.bal j k + D.bal k i + D.bal i j) = D.p i + D.p j + D.p k + (D.bal i j + D.bal j k + D.bal k i) by ring]
theorem sd_symm (S : D.Sym) (i j : ℕ) : D.sd i j = D.sd j i := by
  unfold sd; rw [S.n i j, S.q i j, add_comm (D.w i)]; simp only [and_comm]
theorem bal_symm (i j : ℕ) : D.bal i j = D.bal j i := by unfold bal; simp only [and_comm]
theorem Ord.swap (S : D.Sym) {i j k : ℕ} (h : D.Ord c0 i j k) : D.Ord c0 k j i := by
  have := TileBound.swap' h
  unfold Ord; rw [sd_symm S k j, sd_symm S j i, sd_symm S i k, bal_symm k j, bal_symm j i, bal_symm i k,
    show D.p k + D.p j + D.p i + (D.bal j k + D.bal i j + D.bal k i) = D.p i + D.p j + D.p k + (D.bal i j + D.bal j k + D.bal k i) by ring]
  exact TileBound.rot' this

/-- it is enough to know the bounds for `i ≤ j ≤ k` -/
theorem Ord.of_sorted (S : D.Sym) (h : ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 3 → ¬ k = 1 → D.Ord c0 i j k) {i j k : ℕ} (hi : 1 ≤ i ∧ i ≤ 3) (hj : 1 ≤ j ∧ j ≤ 3)
    (hk : 1 ≤ k ∧ k ≤ 3) (no : ¬ (i = 1 ∧ j = 1 ∧ k = 1)) : D.Ord c0 i j k := by
  rcases le_total i j with a1 | a1 <;> rcases le_total j k with a2 | a2 <;> rcases le_total i k with a3 | a3
  · exact h i j k hi.1 a1 a2 hk.2 (by omega)
  · exact h i j k hi.1 a1 a2 hk.2 (by omega)
  · exact ((h i k j hi.1 a3 a2 hj.2 (by omega)).rot).swap S
  · exact (h k i j hk.1 a3 a1 hj.2 (by omega)).rot
  · exact ((h j i k hj.1 a1 a3 hk.2 (by omega)).rot.rot).swap S
  · exact (h j k i hj.1 a2 a3 hi.2 (by omega)).rot.rot
  · exact (h k j i hk.1 a2 a1 hi.2 (by omega)).swap S
  · exact (h k j i hk.1 a2 a1 hi.2 (by omega)).swap S

/-- The sum over the vertices. `rim`: in a tile without `z`, a side between two neighbours of `z` lies opposite `z` (or there is no transfer). -/
theorem sum_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (z : Fin N) (S : D.Sym) (hub : D.Hub c0)
    (ord : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → D.Ord c0 (lab T z x) (lab T z u) (lab T z y))
    (rim : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → T.edge z x → T.edge z u → (D.b = 0 ∧ D.B = 0) ∨ T.turn u x = z) :
    ∑ v, (2 * Real.pi * (D.w (lab T z v) : ℝ) - (T.nbr v).card * ((D.p (lab T z v) : ℝ) / 2 ^ 16)) ≤ 0 := by
  classical
  have r := H.sphere.toRegular
  have M := H.toMetric
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  let l := lab T z
  let X : Fin N → Fin N → ℝ := fun x u => xs c0 (R x u) (g x u)
  have xe {x u} (e : T.edge x u) : 0 ≤ X x u := by
    have := s.2 _ _ (r.ne e)
    rw [M.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have xr {x u} (e : T.edge x u) : X u x = X x u := by simp only [X, xs, M.prd_rev r e]
  have a := M.prices r (fun v => (D.w (l v) : ℝ)) (fun x u => (D.n (l x) (l u) * X x u + D.q (l x) (l u) * X x u ^ 2) / 2)
    (fun x u => if T.turn x u = z then D.b * X x u + D.B / 2 ^ 16 else if T.turn u x = z then -(D.b * X x u + D.B / 2 ^ 16) else 0) (fun x _ => (D.p (l x) : ℝ) / 2 ^ 16)
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ D.n (l x) (l u) := by exact_mod_cast S.n0 _ _
      have c : (0 : ℝ) ≤ D.q (l x) (l u) := by exact_mod_cast S.q0 _ _
      positivity)
    (fun x u e => by simp only [xr e, S.n (l u), S.q (l u)])
    (fun x u e => by
      have := r.sides e
      simp only [xr e]
      by_cases h1 : T.turn x u = z
      · have h2 : T.turn u x ≠ z := fun h => this (h1.trans h.symm)
        simp only [h1, h2, if_true, if_false]
      · by_cases h2 : T.turn u x = z <;> simp only [h1, h2, if_true, if_false, neg_neg, neg_zero])
    (by
      -- the tile with the marked vertex in the first corner
      have first : ∀ x u y, T.Tri x u y → x = z →
          phi (D.w (l x) + D.w (l u)) ((D.n (l x) (l u) * X x u + D.q (l x) (l u) * X x u ^ 2) / 2)
            (if T.turn x u = z then D.b * X x u + D.B / 2 ^ 16 else if T.turn u x = z then -(D.b * X x u + D.B / 2 ^ 16) else 0) (R x u) (g x u)
          + phi (D.w (l u) + D.w (l y)) ((D.n (l u) (l y) * X u y + D.q (l u) (l y) * X u y ^ 2) / 2)
            (if T.turn u y = z then D.b * X u y + D.B / 2 ^ 16 else if T.turn y u = z then -(D.b * X u y + D.B / 2 ^ 16) else 0) (R x u) (g u y)
          + phi (D.w (l y) + D.w (l x)) ((D.n (l y) (l x) * X y x + D.q (l y) (l x) * X y x ^ 2) / 2)
            (if T.turn y x = z then D.b * X y x + D.B / 2 ^ 16 else if T.turn x y = z then -(D.b * X y x + D.B / 2 ^ 16) else 0) (R x u) (g y x)
          ≤ (D.p (l x) : ℝ) / 2 ^ 16 + (D.p (l u) : ℝ) / 2 ^ 16 + (D.p (l y) : ℝ) / 2 ^ 16 := by
        intro x u y t hx
        subst hx
        have tl := hub _ _ _ _ (M.tile r s t)
        have e1 := M.R_tri t
        have e2 := (M.R_tri t.rot).trans e1
        have lx : l x = 0 := lab_z x
        have lu : l u = 1 := lab_nbr r t.xu
        have ly : l y = 1 := lab_nbr r (r.rev t.yx)
        have n1 : T.turn u x ≠ x := (r.turn_ne (r.rev t.xu)).2
        have n2 : T.turn x y ≠ x := (r.turn_ne (r.rev t.yx)).1
        rw [side_eq, side_eq, side_eq] at tl
        simp only [lx, lu, ly, t.a.next, t.b.next, t.c.next, (r.ne t.yx), (r.ne t.xu).symm, n1, n2, if_true, if_false, X, e1, e2]
        push_cast at tl
        simp only [zero_mul] at tl
        rw [phi_add]
        linarith
      intro x u y t
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      by_cases hx : x = z
      · exact first x u y t hx
      by_cases hu : u = z
      · have := first u y x t.rot hu; rw [e1] at this; linarith
      by_cases hy : y = z
      · have := first y x u t.rot.rot hy; rw [e2] at this; linarith
      have tl := ord x u y t hx hu hy _ _ _ _ (M.tile r s t)
      -- the transfer of a side is determined by the labels
      have side_b : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → ∀ t : ℝ,
          (if T.turn x u = z then D.b * t + D.B / 2 ^ 16 else if T.turn u x = z then -(D.b * t + D.B / 2 ^ 16) else 0) =
            ((if l x = 1 ∧ l u = 1 then -D.b else 0 : ℤ) : ℝ) * t - (D.bal (l x) (l u) : ℝ) / 2 ^ 16 := by
        intro x u y t hx hu hy q
        rw [t.a.next, if_neg hy]
        by_cases h : l x = 1 ∧ l u = 1
        · rw [if_pos h, TagData.bal, if_pos h]
          rcases rim x u y t hx hu hy (lab_one h.1) (lab_one h.2) with b0 | tu
          · simp [b0.1, b0.2]
          · rw [if_pos tu]; push_cast; ring
        · rw [if_neg h, TagData.bal, if_neg h, if_neg]
          · simp
          · intro tu
            have k := r.corner (r.rev t.xu)
            rw [tu] at k
            exact h ⟨lab_nbr r (r.rev k.uy), lab_nbr r k.yx⟩
      simp only [side_b x u y t hx hu hy, side_b u y x t.rot hu hy hx, side_b y x u t.rot.rot hy hx hu]
      unfold TagData.sd at tl
      rw [side_eq, side_eq, side_eq] at tl
      simp only [X, e1, e2, phi_sub]
      push_cast at tl ⊢
      simp only [l]
      linarith)
  simpa only [sum_const, nsmul_eq_mul] using a

/-- the star of a vertex with label `l` and degree `k`, in units of `2⁻¹⁶ 10⁻⁶` -/
def st (D : TagData) (lam : ℤ) (l k : ℕ) : ℤ := D.w l * piHi + (-(k * D.p l) + lam * (6 - k)) * 10 ^ 6

/-- the inequalities between integers for a marked vertex of degree `k` -/
def Num (D : TagData) (N : ℕ) (lam mU m : ℤ) (k : ℕ) : Prop :=
  (∀ l < 4, D.w l ≤ 0) ∧ (∀ d < N, 3 ≤ d → mU * 10 ^ 6 ≤ D.st lam 1 d ∧ (d < 6 → m * 10 ^ 6 ≤ D.st lam 2 d) ∧ (6 ≤ d → m * 10 ^ 6 ≤ D.st lam 3 d)) ∧
    12 * lam * 10 ^ 6 < D.st lam 0 k + (k * mU + (N - 1 - k) * m) * 10 ^ 6

theorem st_le {lam m : ℤ} {l k : ℕ} (hw : D.w l ≤ 0) (h : m ≤ D.st lam l k) :
    (m : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ 2 * Real.pi * D.w l - k * ((D.p l : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - k) := by
  have a := two_pi_ge hw
  have h' : (m : ℝ) ≤ D.w l * piHi + (-(k * D.p l) + lam * (6 - k)) * 10 ^ 6 := by unfold st at h; exact_mod_cast h
  have e : (D.w l : ℝ) * piHi / 10 ^ 6 / 2 ^ 16 - k * ((D.p l : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - k) - m / 10 ^ 6 / 2 ^ 16
      = (D.w l * piHi + (-(k * D.p l) + lam * (6 - k)) * 10 ^ 6 - m) / 10 ^ 6 / 2 ^ 16 := by ring
  have : (0 : ℝ) ≤ ((D.w l : ℝ) * piHi + (-(k * (D.p l : ℝ)) + lam * (6 - k)) * 10 ^ 6 - m) / 10 ^ 6 / 2 ^ 16 :=
    div_nonneg (div_nonneg (by linarith) (by norm_num)) (by norm_num)
  linarith

theorem no_mark (H : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (z : Fin N) (S : D.Sym) (hub : D.Hub c0)
    (ord : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → D.Ord c0 (lab T z x) (lab T z u) (lab T z y))
    (rim : ∀ x u y, T.Tri x u y → x ≠ z → u ≠ z → y ≠ z → T.edge z x → T.edge z u → (D.b = 0 ∧ D.B = 0) ∨ T.turn u x = z)
    {lam mU m : ℤ} (num : D.Num N lam mU m (T.nbr z).card) : False := by
  classical
  obtain ⟨w0, low, tot⟩ := num
  have a := sum_le H s h1 z S hub ord rim
  have dg := H.darts
  have nz : z ∉ T.nbr z := fun h => H.sphere.toRegular.ne (Hull27.Atlas.mem_nbr.mp h) rfl
  have cN (v : Fin N) : (T.nbr v).card < N := by
    have : T.nbr v ⊂ univ := ⟨subset_univ _, fun h => H.sphere.toRegular.ne (Hull27.Atlas.mem_nbr.mp (h (mem_univ v))) rfl⟩
    simpa using card_lt_card this
  let G : Fin N → ℝ := fun v => (m : ℝ) / 2 ^ 16 + (if v = z then (D.st lam 0 (T.nbr z).card : ℝ) / 10 ^ 6 / 2 ^ 16 - (m : ℝ) / 2 ^ 16 else 0)
    + if v ∈ T.nbr z then (mU : ℝ) / 2 ^ 16 - (m : ℝ) / 2 ^ 16 else 0
  have le : ∀ v, G v ≤ 2 * Real.pi * (D.w (lab T z v) : ℝ) - (T.nbr v).card * ((D.p (lab T z v) : ℝ) / 2 ^ 16) + (lam : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) := by
    intro v
    have l := low _ (cN v) (H.sphere.toRegular.degree v)
    have cs (n : ℤ) : ((n * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (n : ℝ) / 2 ^ 16 := by push_cast; ring
    by_cases hv : v = z
    · subst hv
      have := st_le (D := D) (lam := lam) (k := (T.nbr v).card) (w0 0 (by norm_num)) le_rfl
      simp only [G, nz, if_true, if_false, lab_z]
      linarith
    by_cases hn : v ∈ T.nbr z
    · have := st_le (D := D) (w0 1 (by norm_num)) l.1
      rw [cs] at this
      simp only [G, hv, hn, if_true, if_false, lab_nbr H.sphere.toRegular (Hull27.Atlas.mem_nbr.mp hn)]
      linarith
    · have ne : ¬ T.edge z v := fun h => hn (Hull27.Atlas.mem_nbr.mpr h)
      by_cases h6 : (T.nbr v).card < 6
      · have := st_le (D := D) (w0 2 (by norm_num)) (l.2.1 h6)
        rw [cs] at this
        simp only [G, hv, hn, if_false, lab, ne, h6, if_true]
        linarith
      · have := st_le (D := D) (w0 3 (by norm_num)) (l.2.2 (not_lt.mp h6))
        rw [cs] at this
        simp only [G, hv, hn, if_false, lab, ne, h6]
        linarith
  have b := sum_le_sum fun v (_ : v ∈ univ) => le v
  have b' : ∑ v, (lam : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((lam : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [sum_add_distrib, b'] at b
  simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true, sum_ite_mem, univ_inter] at b
  have t : (12 : ℝ) * lam * 10 ^ 6 < D.st lam 0 (T.nbr z).card + ((T.nbr z).card * mU + (N - 1 - (T.nbr z).card) * m) * 10 ^ 6 := by exact_mod_cast tot
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have e1 : (12 : ℝ) * lam * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = 12 * (lam / 2 ^ 16) := by ring
  have e2 : ((D.st lam 0 (T.nbr z).card : ℝ) + ((T.nbr z).card * mU + (N - 1 - (T.nbr z).card) * m) * 10 ^ 6) / 10 ^ 6 / 2 ^ 16
      = (D.st lam 0 (T.nbr z).card : ℝ) / 10 ^ 6 / 2 ^ 16 + (T.nbr z).card * (mU / 2 ^ 16) + (N - 1 - (T.nbr z).card) * (m / 2 ^ 16) := by ring
  rw [e1, e2] at t'
  linarith

/-- the nine tiles without the marked vertex, except three neighbours of it -/
def Ords (D : TagData) (c0 : ℝ) : Prop := ∀ i j k, 1 ≤ i → i ≤ j → j ≤ k → k ≤ 3 → ¬ k = 1 → D.Ord c0 i j k

end TagData

/-- two neighbours of a vertex of degree 3 that form an edge span a tile with it -/
theorem Hull27.Atlas.Regular.rim_three (r : T.Regular) {z : Fin N} (h3 : (T.nbr z).card = 3) {x u : Fin N} (zx : T.edge z x) (zu : T.edge z u) (e : T.edge x u) :
    T.turn x u = z ∨ T.turn u x = z := by
  classical
  have a := r.corner zx
  set b := T.turn z x with hb
  have c' := r.corner (r.rev a.yx)
  set c := T.turn z b with hc
  have bx : b ≠ x := (r.ne a.uy).symm
  have cb : c ≠ b := (r.ne c'.uy).symm
  have cx : c ≠ x := fun h => by
    have h1 := c'.c.next
    have h2 := a.a.next
    rw [h] at h1
    exact Hull27.Atlas.Arc.not_rev a.c r (h ▸ c'.c)
  have nz : T.nbr z = {x, b, c} := by
    symm
    refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact Hull27.Atlas.mem_nbr.mpr zx
      · exact Hull27.Atlas.mem_nbr.mpr (r.rev a.yx)
      · exact Hull27.Atlas.mem_nbr.mpr (r.rev c'.yx)
    · rw [h3, card_eq_three.mpr ⟨x, b, c, bx.symm, cx.symm, cb.symm, rfl⟩]
  have hu : u ∈ T.nbr z := Hull27.Atlas.mem_nbr.mpr zu
  rw [nz] at hu
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with hu | hu | hu
  · exact absurd hu (r.ne e).symm
  · left; rw [hu]; exact a.b.next
  · right
    have t := r.corner (r.rev zx)
    have m : T.turn x z ∈ T.nbr z := Hull27.Atlas.mem_nbr.mpr t.uy
    rw [nz] at m
    simp only [mem_insert, mem_singleton] at m
    rcases m with m | m | m
    · exact absurd m (r.turn_ne (r.rev zx)).1
    · exact absurd (r.inj (r.rev zx) c'.yx (m.trans c'.c.next.symm)) cx.symm
    · rw [hu, ← m]; exact t.c.next

/-- **No vertex of degree 3**, with labels. -/
theorem four_le_of_tags (D : TagData) (S : D.Sym) (h1 : c0 < 1) (hub : D.Hub c0) (ord : D.Ords c0) {lam mU m : ℤ} (hN : 5 ≤ N) (num : D.Num N lam mU m 3)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : 4 ≤ (T.nbr v).card := by
  by_contra h
  have h3 : (T.nbr v).card = 3 := by have := H.sphere.toRegular.degree v; omega
  have r := H.sphere.toRegular
  have rim : ∀ x u y, T.Tri x u y → x ≠ v → u ≠ v → y ≠ v → T.edge v x → T.edge v u → T.turn u x = v := fun x u y t _ _ hy a b =>
    (r.rim_three h3 a b t.xu).resolve_left fun h => hy (t.a.next.symm.trans h)
  refine TagData.no_mark H s h1 v S hub (fun x u y t hx hu hy => TagData.Ord.of_sorted S ord (lab_range hx) (lab_range hu) (lab_range hy) ?_)
    (fun x u y t hx hu hy a b => Or.inr (rim x u y t hx hu hy a b)) (h3 ▸ num)
  rintro ⟨a, b, c⟩
  exact H.one_rim hN h3 t ⟨rim x u y t hx hu hy (lab_one a) (lab_one b), rim u y x t.rot hu hy hx (lab_one b) (lab_one c)⟩

/-- **No vertex of degree at least `k0`**, with labels. -/
theorem lt_of_tags (D : TagData) (S : D.Sym) (h1 : c0 < 1) (hub : D.Hub c0) (ord : D.Ords c0) (o1 : D.Ord c0 1 1 1) {lam mU m : ℤ} {k0 : ℕ}
    (num : (D.b = 0 ∧ D.B = 0) ∧ ∀ k < N, k0 ≤ k → D.Num N lam mU m k) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin N) : (T.nbr v).card < k0 := by
  by_contra h
  have cN : (T.nbr v).card < N := by
    have : T.nbr v ⊂ univ := ⟨subset_univ _, fun h => H.sphere.toRegular.ne (Hull27.Atlas.mem_nbr.mp (h (mem_univ v))) rfl⟩
    simpa using card_lt_card this
  refine TagData.no_mark H s h1 v S hub (fun x u y t hx hu hy => ?_) (fun x u y t _ _ _ _ _ => Or.inl num.1) (num.2 _ cN (not_lt.mp h))
  by_cases no : lab T v x = 1 ∧ lab T v u = 1 ∧ lab T v y = 1
  · rw [no.1, no.2.1, no.2.2]; exact o1
  · exact TagData.Ord.of_sorted S ord (lab_range hx) (lab_range hu) (lab_range hy) no

end Tammes

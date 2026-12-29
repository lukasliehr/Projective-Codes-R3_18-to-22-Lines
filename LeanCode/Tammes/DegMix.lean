import Tammes.DegSat

/-! # The basic inequality with integers on the vertices, darts and tiles, and one marked vertex

`sum_tiles`: weights `w` on the vertices, `n, q` on the edges, `b` on the darts (opposite signs on the two sides), `P` on the tiles.
`sum_corners`: the same with prices `p` of the corners and constants `B` that pass through the edges.
`Hub`: one marked vertex `C`; every coefficient depends on labels of the vertices only; `b` and `B` pass through the edges opposite `C`. -/

namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem sum_tiles (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (w : Fin N → ℤ) (n q b : Fin N → Fin N → ℤ) (P : Fin N → Fin N → Fin N → ℤ)
    (n0 : ∀ x u, 0 ≤ n x u) (q0 : ∀ x u, 0 ≤ q x u) (ns : ∀ x u, T.edge x u → n u x = n x u) (qs : ∀ x u, T.edge x u → q u x = q x u)
    (bs : ∀ x u, T.edge x u → b u x = -b x u) (Pr : ∀ x u y, T.Tri x u y → P u y x = P x u y)
    (h : ∀ x u y, T.Tri x u y → TileBound c0 (w x + w u, n x u, q x u, b x u) (w u + w y, n u y, q u y, b u y) (w y + w x, n y x, q y x, b y x) (P x u y)) :
    3 * (2 * Real.pi * 2 ^ 16 * ((∑ v, w v : ℤ) : ℝ)) ≤ ((∑ x, ∑ u ∈ T.nbr x, P x u (T.turn x u) : ℤ) : ℝ) := by
  have cv : (0 : ℝ) < 1 - c0 := by linarith
  have xe {x u} (e : T.edge x u) : 0 ≤ xs c0 (R x u) (g x u) := by
    have := s.2 _ _ (r.ne e)
    rw [M.prd_eq e] at this
    exact div_nonneg (by linarith) cv.le
  have a1 := M.prices r (fun v => (w v : ℝ)) (fun x u => (n x u * xs c0 (R x u) (g x u) + q x u * xs c0 (R x u) (g x u) ^ 2) / 2) (fun x u => b x u * xs c0 (R x u) (g x u))
    (fun x u => (P x u (T.turn x u) : ℝ) / 2 ^ 16 / 3)
    (fun x u e => by
      have a := xe e
      have b : (0 : ℝ) ≤ n x u := by exact_mod_cast n0 _ _
      have c : (0 : ℝ) ≤ q x u := by exact_mod_cast q0 _ _
      positivity)
    (fun x u e => by simp only [xs, M.prd_rev r e, ns x u e, qs x u e])
    (fun x u e => by simp only [xs, M.prd_rev r e, bs x u e]; push_cast; ring)
    (fun x u y t => by
      have tl := h _ _ _ t _ _ _ _ (M.tile r s t)
      have e1 := M.R_tri t
      have e2 := (M.R_tri t.rot).trans e1
      rw [side_eq, side_eq, side_eq] at tl
      simp only [t.a.next, t.b.next, t.c.next, e1, e2, Pr _ _ _ t, Pr _ _ _ t.rot]
      push_cast at tl
      linarith)
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (P x u (T.turn x u) : ℝ) / 2 ^ 16 / 3 = ((∑ x, ∑ u ∈ T.nbr x, P x u (T.turn x u) : ℤ) : ℝ) / 2 ^ 16 / 3 := by
    push_cast; simp only [← sum_div]
  rw [sum_sub_distrib, ← mul_sum, a2] at a1
  have a3 : ((∑ v, w v : ℤ) : ℝ) = ∑ v, (w v : ℝ) := by push_cast; rfl
  rw [a3]
  have a4 : 2 * Real.pi * ∑ v, (w v : ℝ) ≤ ((∑ x, ∑ u ∈ T.nbr x, P x u (T.turn x u) : ℤ) : ℝ) / 2 ^ 16 / 3 := by linarith
  rw [div_div, le_div_iff₀ (by norm_num)] at a4
  linarith

/-- the reverse dart -/
theorem Hull27.Atlas.Regular.sum_dart_rev (r : T.Regular) (F : Fin N → Fin N → ℤ) : ∑ x, ∑ u ∈ T.nbr x, F u x = ∑ x, ∑ u ∈ T.nbr x, F x u := by
  simp only [Atlas.nbr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  by_cases e : T.edge x u
  · rw [if_pos e, if_pos (r.rev e)]
  · rw [if_neg e, if_neg fun h => e (r.rev h)]

theorem sum_corners (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (w : Fin N → ℤ) (n q b p B : Fin N → Fin N → ℤ)
    (n0 : ∀ x u, 0 ≤ n x u) (q0 : ∀ x u, 0 ≤ q x u) (ns : ∀ x u, T.edge x u → n u x = n x u) (qs : ∀ x u, T.edge x u → q u x = q x u)
    (bs : ∀ x u, T.edge x u → b u x = -b x u) (Bs : ∀ x u, T.edge x u → B u x = -B x u)
    (h : ∀ x u y, T.Tri x u y → TileBound c0 (w x + w u, n x u, q x u, b x u) (w u + w y, n u y, q u y, b u y) (w y + w x, n y x, q y x, b y x)
      (p x u + p u y + p y x - (B x u + B u y + B y x))) :
    2 * Real.pi * 2 ^ 16 * ((∑ v, w v : ℤ) : ℝ) ≤ ((∑ x, ∑ u ∈ T.nbr x, p x u : ℤ) : ℝ) := by
  have a := sum_tiles r M s h1 w n q b (fun x u y => p x u + p u y + p y x - (B x u + B u y + B y x)) n0 q0 ns qs bs (fun x u y _ => by ring) h
  have e : ∑ x, ∑ u ∈ T.nbr x, (p x u + p u (T.turn x u) + p (T.turn x u) x - (B x u + B u (T.turn x u) + B (T.turn x u) x)) = 3 * ∑ x, ∑ u ∈ T.nbr x, p x u := by
    have turn (F : Fin N → Fin N → ℤ) : ∑ x, ∑ u ∈ T.nbr x, F u (T.turn x u) = ∑ x, ∑ u ∈ T.nbr x, F x u := by
      have := r.sum_dart_turn fun x u => (F x u : ℝ)
      exact_mod_cast this
    have turn2 (F : Fin N → Fin N → ℤ) : ∑ x, ∑ u ∈ T.nbr x, F (T.turn x u) x = ∑ x, ∑ u ∈ T.nbr x, F x u := by
      rw [← turn F, ← turn fun u y => F y (T.turn u y)]
      exact sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (Hull27.Atlas.mem_nbr.mp hu)).b.next]
    have b0 : ∑ x, ∑ u ∈ T.nbr x, B x u = 0 := by
      have b1 := r.sum_dart_rev B
      have b2 : ∑ x, ∑ u ∈ T.nbr x, B u x = ∑ x, ∑ u ∈ T.nbr x, -B x u := sum_congr rfl fun x _ => sum_congr rfl fun u hu => Bs _ _ (Hull27.Atlas.mem_nbr.mp hu)
      simp only [sum_neg_distrib] at b2
      linarith
    simp only [sum_sub_distrib, sum_add_distrib, turn p, turn B, turn2 p, turn2 B, b0]
    ring
  rw [e] at a
  push_cast at a ⊢
  linarith

/-! ## One marked vertex -/

/-- the edge `x u` lies opposite `C`: `1` if `C` is on its left side, `-1` if it is on the right side -/
def opp (T : Atlas N) (C x u : Fin N) : ℤ := (if T.turn x u = C then 1 else 0) - if T.turn u x = C then 1 else 0
theorem opp_rev (C x u : Fin N) : opp T C u x = -opp T C x u := by unfold opp; ring

/-- If two sides of a tile lie opposite `C`, seen from outside, then their common corner has degree 3. -/
theorem Hull27.Atlas.Regular.two_rims (r : T.Regular) {C x u y : Fin N} (t : T.Tri x u y) (h1 : T.turn u x = C) (h2 : T.turn y u = C) : (T.nbr u).card ≤ 3 := by
  classical
  have a : T.Tri u x C := by have := r.corner (r.rev t.xu); rwa [h1] at this
  have b : T.Tri y u C := by have := r.corner (r.rev t.uy); rwa [h2] at this
  have : T.nbr u ⊆ {x, y, C} := fun j hj => r.cycle u (· ∈ ({x, y, C} : Finset (Fin N))) (fun k _ hk => by
    simp only [mem_insert, mem_singleton] at hk ⊢
    rcases hk with rfl | rfl | rfl
    · exact Or.inr (Or.inl t.a.next)
    · exact Or.inr (Or.inr b.a.next)
    · exact Or.inl a.c.next) x t.xu (by simp) j (r.rev (Hull27.Atlas.mem_nbr.mp hj))
  exact (card_le_card this).trans card_le_three

/-- coefficients that depend on labels; `nc`: the labels of the neighbours of the marked vertex -/
structure Hub where
  w : ℕ → ℤ
  n : ℕ → ℕ → ℤ
  q : ℕ → ℕ → ℤ
  b : ℕ → ℕ → ℤ
  nc : ℕ → Bool

structure Hub.Sym (D : Hub) : Prop where
  n : ∀ i j, D.n i j = D.n j i
  q : ∀ i j, D.q i j = D.q j i
  b : ∀ i j, D.b i j = D.b j i
  n0 : ∀ i j, 0 ≤ D.n i j
  q0 : ∀ i j, 0 ≤ D.q i j

/-- the side between the labels `i` and `j`, transfer with the sign `e` if both are neighbours of the marked vertex -/
def Hub.sd (D : Hub) (e : ℤ) (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.w i + D.w j, D.n i j, D.q i j, if D.nc i && D.nc j then e * D.b i j else 0)
/-- the constant that passes through this side -/
def Hub.cs (D : Hub) (B : ℕ → ℕ → ℤ) (e : ℤ) (i j : ℕ) : ℤ := if D.nc i && D.nc j then e * B i j else 0

variable {D : Hub}
theorem Hub.sd_symm (S : D.Sym) (e : ℤ) (i j : ℕ) : D.sd e i j = D.sd e j i := by
  unfold Hub.sd; rw [S.n i j, S.q i j, S.b i j, add_comm (D.w i), Bool.and_comm]

/-- the labels fit to the marked vertex -/
structure Hub.Fit (D : Hub) (T : Atlas N) (C : Fin N) (l : Fin N → ℕ) : Prop where
  nbr : ∀ v, D.nc (l v) = true ↔ T.edge C v
  /-- an edge between two neighbours of the marked vertex spans a tile with it -/
  rim : ∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C

theorem Hub.Fit.opp_out {C : Fin N} {l : Fin N → ℕ} (r : T.Regular) (F : D.Fit T C l) {x u y : Fin N} (t : T.Tri x u y) (hy : y ≠ C) :
    opp T C x u = if D.nc (l x) && D.nc (l u) then -1 else 0 := by
  unfold opp; rw [t.a.next, if_neg hy]
  by_cases h : T.turn u x = C
  · have k := r.corner (r.rev t.xu)
    rw [h] at k
    rw [if_pos h, (F.nbr x).mpr (r.rev k.uy), (F.nbr u).mpr k.yx]; simp
  · rw [if_neg h, if_neg]; · simp
    intro e; rw [Bool.and_eq_true] at e
    rcases F.rim x u ((F.nbr x).mp e.1) ((F.nbr u).mp e.2) t.xu with a | a
    · exact hy (t.a.next.symm.trans a)
    · exact h a
theorem Hub.Fit.opp_in {C : Fin N} {l : Fin N → ℕ} (r : T.Regular) (F : D.Fit T C l) {u y : Fin N} (t : T.Tri C u y) :
    opp T C C u = 0 ∧ opp T C u y = 1 ∧ opp T C y C = 0 ∧ D.nc (l u) = true ∧ D.nc (l y) = true := by
  have n1 := r.turn_ne (r.rev t.xu)
  have n2 := r.turn_ne (r.rev t.yx)
  have s := r.sides t.uy
  rw [t.b.next] at s
  refine ⟨?_, ?_, ?_, (F.nbr u).mpr t.xu, (F.nbr y).mpr (r.rev t.yx)⟩ <;> unfold opp
  · rw [t.a.next, if_neg (r.ne t.yx), if_neg n1.2]; rfl
  · rw [t.b.next, if_pos rfl, if_neg s.symm]; rfl
  · rw [t.c.next, if_neg (r.ne t.xu).symm, if_neg n2.1]; rfl

theorem Hub.nc_mark {C : Fin N} {l : Fin N → ℕ} (r : T.Regular) (F : D.Fit T C l) : D.nc (l C) = false := by
  by_contra h
  exact r.ne ((F.nbr C).mp (by simpa using h)) rfl

/-- the tiles of the marked vertex and the other tiles, with the bound `P` -/
structure Hub.Tiles (D : Hub) (T : Atlas N) (c0 : ℝ) (C : Fin N) (l : Fin N → ℕ) (P : Fin N → Fin N → Fin N → ℤ) : Prop where
  hub : ∀ u y, T.Tri C u y → TileBound c0 (D.sd 1 (l C) (l u)) (D.sd 1 (l u) (l y)) (D.sd 1 (l y) (l C)) (P C u y)
  ord : ∀ x u y, T.Tri x u y → x ≠ C → u ≠ C → y ≠ C → TileBound c0 (D.sd (-1) (l x) (l u)) (D.sd (-1) (l u) (l y)) (D.sd (-1) (l y) (l x)) (P x u y)

theorem Hub.Tiles.all {C : Fin N} {l : Fin N → ℕ} {P : Fin N → Fin N → Fin N → ℤ} (r : T.Regular) (F : D.Fit T C l) (H : D.Tiles T c0 C l P)
    (Pr : ∀ x u y, T.Tri x u y → P u y x = P x u y) {x u y : Fin N} (t : T.Tri x u y) :
    TileBound c0 (D.w (l x) + D.w (l u), D.n (l x) (l u), D.q (l x) (l u), opp T C x u * D.b (l x) (l u))
      (D.w (l u) + D.w (l y), D.n (l u) (l y), D.q (l u) (l y), opp T C u y * D.b (l u) (l y))
      (D.w (l y) + D.w (l x), D.n (l y) (l x), D.q (l y) (l x), opp T C y x * D.b (l y) (l x)) (P x u y) := by
  have c0' := Hub.nc_mark r F
  have first : ∀ u y, T.Tri C u y → TileBound c0 (D.w (l C) + D.w (l u), D.n (l C) (l u), D.q (l C) (l u), opp T C C u * D.b (l C) (l u))
      (D.w (l u) + D.w (l y), D.n (l u) (l y), D.q (l u) (l y), opp T C u y * D.b (l u) (l y))
      (D.w (l y) + D.w (l C), D.n (l y) (l C), D.q (l y) (l C), opp T C y C * D.b (l y) (l C)) (P C u y) := fun u y t => by
    have a := H.hub u y t
    obtain ⟨e1, e2, e3, e4, e5⟩ := F.opp_in r t
    simpa only [Hub.sd, e1, e2, e3, e4, e5, c0', Bool.false_and, Bool.and_false, Bool.and_self, if_true, zero_mul, Bool.false_eq_true, if_false] using a
  by_cases hx : x = C
  · subst hx; exact first _ _ t
  by_cases hu : u = C
  · subst hu; rw [← Pr _ _ _ t]; exact TileBound.rot' (TileBound.rot' (first _ _ t.rot))
  by_cases hy : y = C
  · subst hy; rw [← Pr _ _ _ t, ← Pr _ _ _ t.rot]; exact TileBound.rot' (first _ _ t.rot.rot)
  · have a := H.ord x u y t hx hu hy
    rw [F.opp_out r t hy, F.opp_out r t.rot hx, F.opp_out r t.rot.rot hu]
    simpa only [Hub.sd, ite_mul, zero_mul] using a

/-- **One marked vertex, prices of tiles by labels** -/
theorem Hub.sum_tiles (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (S : D.Sym) {C : Fin N} {l : Fin N → ℕ} (F : D.Fit T C l)
    {P : Fin N → Fin N → Fin N → ℤ} (H : D.Tiles T c0 C l P) (Pr : ∀ x u y, T.Tri x u y → P u y x = P x u y) :
    3 * (2 * Real.pi * 2 ^ 16 * ((∑ v, D.w (l v) : ℤ) : ℝ)) ≤ ((∑ x, ∑ u ∈ T.nbr x, P x u (T.turn x u) : ℤ) : ℝ) :=
  Tammes.sum_tiles r M s h1 (fun v => D.w (l v)) (fun x u => D.n (l x) (l u)) (fun x u => D.q (l x) (l u)) (fun x u => opp T C x u * D.b (l x) (l u)) P
    (fun _ _ => S.n0 _ _) (fun _ _ => S.q0 _ _) (fun _ _ _ => S.n _ _) (fun _ _ _ => S.q _ _) (fun x u _ => by simp only [opp_rev C x u, S.b (l u)]; ring) Pr
    fun _ _ _ t => H.all r F Pr t

/-- **One marked vertex, prices of corners by labels**, with constants `B` that pass through the edges opposite the marked vertex; `E u`: extra price of the corner of `C`
in the tile that begins with `C u` -/
theorem Hub.sum_corners (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (S : D.Sym) {C : Fin N} {l : Fin N → ℕ} (F : D.Fit T C l) (p : ℕ → ℤ)
    (B : ℕ → ℕ → ℤ) (Bs : ∀ i j, B i j = B j i) (E : Fin N → ℤ)
    (hub : ∀ u y, T.Tri C u y → TileBound c0 (D.sd 1 (l C) (l u)) (D.sd 1 (l u) (l y)) (D.sd 1 (l y) (l C)) (p (l C) + E u + p (l u) + p (l y) - B (l u) (l y)))
    (ord : ∀ x u y, T.Tri x u y → x ≠ C → u ≠ C → y ≠ C → TileBound c0 (D.sd (-1) (l x) (l u)) (D.sd (-1) (l u) (l y)) (D.sd (-1) (l y) (l x))
      (p (l x) + p (l u) + p (l y) - (D.cs B (-1) (l x) (l u) + D.cs B (-1) (l u) (l y) + D.cs B (-1) (l y) (l x)))) :
    2 * Real.pi * 2 ^ 16 * ((∑ v, D.w (l v) : ℤ) : ℝ) ≤ ((∑ v, (T.nbr v).card * p (l v) + ∑ u ∈ T.nbr C, E u : ℤ) : ℝ) := by
  let q : Fin N → Fin N → ℤ := fun x u => p (l x) + if x = C then E u else 0
  have H : D.Tiles T c0 C l (fun x u y => q x u + q u y + q y x - (opp T C x u * B (l x) (l u) + opp T C u y * B (l u) (l y) + opp T C y x * B (l y) (l x))) := by
    refine ⟨fun u y t => ?_, fun x u y t hx hu hy => ?_⟩
    · obtain ⟨e1, e2, e3, -, -⟩ := F.opp_in r t
      have a := hub u y t
      simpa only [q, e1, e2, e3, zero_mul, one_mul, zero_add, add_zero, if_true, (r.ne t.xu).symm, r.ne t.yx, if_false] using a
    · have a := ord x u y t hx hu hy
      simp only [q, F.opp_out r t hy, F.opp_out r t.rot hx, F.opp_out r t.rot.rot hu, hx, hu, hy, if_false, add_zero]
      simpa only [Hub.cs, ite_mul, zero_mul] using a
  have a := Tammes.sum_corners r M s h1 (fun v => D.w (l v)) (fun x u => D.n (l x) (l u)) (fun x u => D.q (l x) (l u))
    (fun x u => opp T C x u * D.b (l x) (l u)) q (fun x u => opp T C x u * B (l x) (l u))
    (fun _ _ => S.n0 _ _) (fun _ _ => S.q0 _ _) (fun _ _ _ => S.n _ _) (fun _ _ _ => S.q _ _) (fun x u _ => by simp only [opp_rev C x u, S.b (l u)]; ring)
    (fun x u _ => by simp only [opp_rev C x u, Bs (l u)]; ring) fun x u y t => H.all r F (fun _ _ _ _ => by ring) t
  have e : ∑ x, ∑ u ∈ T.nbr x, q x u = ∑ v, (T.nbr v).card * p (l v) + ∑ u ∈ T.nbr C, E u := by
    have (x : Fin N) : ∑ u ∈ T.nbr x, q x u = (T.nbr x).card * p (l x) + if x = C then ∑ u ∈ T.nbr C, E u else 0 := by
      simp only [q, sum_add_distrib, sum_const, nsmul_eq_mul]
      split_ifs with h
      · rw [h]
      · simp
    simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  rwa [e] at a

end Tammes

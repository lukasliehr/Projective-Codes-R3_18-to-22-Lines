import Tammes.CertBox

/-! # Weights and multipliers of both signs

A certificate for a box may use more than `Tammes/CertBox.lean`: weights `w` of both signs, and for every edge a multiplier `p x = n0 + n x + q x ^ 2` of the convexity
`0 ≤ Ω(edge)` that is nonnegative only on the interval of the edge (`polyOK`: tested at the two ends). The function of the dart `x u` is `A Ω + n x Ω + q x² Ω + b x` with
`A = w x + w u + n0 x u`; the sign of each of the four numbers decides between the upper and the lower table (`ndv4`).
* `box_of_nodes4`: bounds at the nodes give `BoxBound`, without conditions on the signs;
* `box_cert`: the inequality of one certificate for one box, for any way of storing it;
* `gapOK_out`: the last test, with the sign of the sum of the weights. -/

noncomputable section
namespace Tammes.Grid
open FaceK (nd)

/-- the value of a side at a node; the sign of every coefficient decides the table -/
def ndv4 (r i : ℕ) (f : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ f.1 then f.1 * nd r i 5 else f.1 * nd r i 6) + (if 0 ≤ f.2.1 then f.2.1 * nd r i 9 else f.2.1 * nd r i 10)
    + (if 0 ≤ f.2.2.1 then f.2.2.1 * nd r i 11 else f.2.2.1 * nd r i 12) + (if 0 ≤ f.2.2.2 then f.2.2.2 * nd r i 7 else f.2.2.2 * nd r i 8)

/-- one side in a cell -/
theorem side_le4 {c0 : ℝ} {l : List ℕ} {m k : ℕ} {lam b R g : ℝ} (h : InCell c0 l m k lam b R g) {f : ℤ × ℤ × ℤ × ℤ}
    {i : ℕ} (hi : i < m) {be : ℝ} (h0 : 0 ≤ be) (h1 : be ≤ 1) (e : b = i + be) :
    2 ^ 16 * side c0 f.1 f.2.1 f.2.2.1 f.2.2.2 R g ≤ bil (fun k i => (ndv4 (l.getD k 0) i f : ℤ)) k lam i be := by
  have w := h i hi be h0 h1 e
  have w0 := w 0; have w1 := w 1; have w2 := w 2; have w3 := w 3
  simp only [F4] at w0 w1 w2 w3
  have sg (a : ℤ) (t U L : ℝ) (lo : L ≤ t) (up : t ≤ U) : (a : ℝ) * t ≤ if 0 ≤ a then (a : ℝ) * U else (a : ℝ) * L := by
    split_ifs with s
    · exact mul_le_mul_of_nonneg_left up (by exact_mod_cast s)
    · exact mul_le_mul_of_nonpos_left lo (by exact_mod_cast (not_le.mp s).le)
  have t0 := sg f.1 _ _ _ w0.1 w0.2
  have t1 := sg f.2.2.2 _ _ _ w1.1 w1.2
  have t2 := sg f.2.1 _ _ _ w2.1 w2.2
  have t3 := sg f.2.2.1 _ _ _ w3.1 w3.2
  have e : (fun k i => ((ndv4 (l.getD k 0) i f : ℤ) : ℝ)) = fun k i => (f.1 : ℝ) * tb l (if 0 ≤ f.1 then 5 else 6) k i + (f.2.1 : ℝ) * tb l (if 0 ≤ f.2.1 then 9 else 10) k i
      + (f.2.2.1 : ℝ) * tb l (if 0 ≤ f.2.2.1 then 11 else 12) k i + (f.2.2.2 : ℝ) * tb l (if 0 ≤ f.2.2.2 then 7 else 8) k i := by
    funext k i; unfold ndv4 tb; split_ifs <;> push_cast <;> ring
  rw [e, bil_lin]
  have s : 2 ^ 16 * side c0 f.1 f.2.1 f.2.2.1 f.2.2.2 R g = f.1 * (2 ^ 16 * om R g) + f.2.1 * (2 ^ 16 * (xs c0 R g * om R g))
      + f.2.2.1 * (2 ^ 16 * (xs c0 R g ^ 2 * om R g)) + f.2.2.2 * (2 ^ 16 * xs c0 R g) := by unfold side; ring
  rw [s]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · refine t0.trans (le_of_eq ?_); split_ifs <;> rfl
  · refine t2.trans (le_of_eq ?_); split_ifs <;> rfl
  · refine t3.trans (le_of_eq ?_); split_ifs <;> rfl
  · refine t1.trans (le_of_eq ?_); split_ifs <;> rfl

/-- `Grid.box` for coefficients of both signs -/
theorem box4 {c0 : ℝ} {m : ℕ} {l : List ℕ} (C : Cov c0 m l) (hm : 0 < m) {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ} {lo0 hi0 lo1 hi1 lo2 hi2 : ℤ}
    (H : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → Keep l m k i0 lo0 hi0 → Keep l m k i1 lo1 hi1 → Keep l m k i2 lo2 hi2 →
      ndv4 (l.getD k 0) i0 f0 + ndv4 (l.getD k 0) i1 f1 + ndv4 (l.getD k 0) i2 f2 ≤ M)
    {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2) (x0 : (lo0 : ℝ) ≤ 2 ^ 16 * xs c0 R g0 ∧ 2 ^ 16 * xs c0 R g0 ≤ hi0)
    (x1 : (lo1 : ℝ) ≤ 2 ^ 16 * xs c0 R g1 ∧ 2 ^ 16 * xs c0 R g1 ≤ hi1) (x2 : (lo2 : ℝ) ≤ 2 ^ 16 * xs c0 R g2 ∧ 2 ^ 16 * xs c0 R g2 ≤ hi2) :
    side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2 ≤ M / 2 ^ 16 := by
  obtain ⟨k, hk, lam, l0, l1, b0, b1, b2, h0, h1, h2, sum, c1, c2, c3⟩ := C _ _ _ _ t
  obtain ⟨i0, p0, e0, r0, s0, t0⟩ := place hm h0 (by linarith)
  obtain ⟨i1, p1, e1, r1, s1, t1⟩ := place hm h1 (by linarith)
  obtain ⟨i2, p2, e2, r2, s2, t2⟩ := place hm h2 (by linarith)
  have a0 := side_le4 (f := f0) c1 p0 r0 s0 t0
  have a1 := side_le4 (f := f1) c2 p1 r1 s1 t1
  have a2 := side_le4 (f := f2) c3 p2 r2 s2 t2
  have lev : ∀ k1, (k1 = k ∨ k1 = k + 1) → _ := fun k1 hk1 =>
    level_le (m := m) (M := (M : ℝ)) (fun i => ((ndv4 (l.getD k1 0) i f0 : ℤ) : ℝ)) (fun i => ((ndv4 (l.getD k1 0) i f1 : ℤ) : ℝ))
      (fun i => ((ndv4 (l.getD k1 0) i f2 : ℤ) : ℝ)) r0 s0 r1 s1 r2 s2 (by rw [← t0, ← t1, ← t2]; exact sum)
      (fun j0 j1 j2 a b c d => by
        have := H k1 (by omega) j0 j1 j2 d (keep_of c1 hk l0 l1 p0 r0 s0 t0 x0.1 x0.2 hk1 a) (keep_of c2 hk l0 l1 p1 r1 s1 t1 x1.1 x1.2 hk1 b)
          (keep_of c3 hk l0 l1 p2 r2 s2 t2 x2.1 x2.2 hk1 c)
        exact_mod_cast this)
  have u := mul_le_mul_of_nonneg_left (lev k (.inl rfl)) (sub_nonneg.mpr l1)
  have v := mul_le_mul_of_nonneg_left (lev (k + 1) (.inr rfl)) l0
  unfold bil at a0 a1 a2
  rw [le_div_iff₀ (by norm_num)]
  linarith

end Tammes.Grid

namespace Tammes.CertK
open FaceK (force and2 nd)
open Grid (ndv4)
open scoped RealInnerProductSpace

section nodes
variable {c0 : ℝ} {m : ℕ} {l d : List ℕ} {T : Tb} {D : Db}
/-- `box_of_nodes` for coefficients of both signs; `Cov` is all that is needed from the tables -/
theorem box_of_nodes4 (cov : Grid.Cov c0 m l) (m0 : 0 < m) {b0 b1 b2 : ℕ} {f0 f1 f2 : ℤ × ℤ × ℤ × ℤ} {M : ℤ}
    (h : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m → KF l (m + 1) k i0 b0 → KF l (m + 1) k i1 b1 → KF l (m + 1) k i2 b2 →
      ndv4 (l.getD k 0) i0 f0 + ndv4 (l.getD k 0) i1 f1 + ndv4 (l.getD k 0) i2 f2 ≤ M) : BoxBound c0 b0 b1 b2 f0 f1 f2 M :=
  fun _ _ _ _ t x0 x1 x2 => Grid.box4 cov m0
    (fun k hk i0 i1 i2 hi K0 K1 K2 => h k hk i0 i1 i2 hi (keep_KF K0) (keep_KF K1) (keep_KF K2)) t x0.bd x1.bd x2.bd
end nodes

/-! ### The multiplier of an edge -/
/-- `n0 + n x + q x ^ 2 ≥ 0` at the two ends of the interval `f` (field of a box, `f % 4096 ≤ 1024 x ≤ f / 4096`); between them because `n ≥ 0` or `q ≤ 0` -/
def polyOK (n0 n q : ℤ) (f : ℕ) : Bool :=
  decide ((0 ≤ n ∨ q ≤ 0) ∧ 0 ≤ n0 * 1048576 + n * (1024 * (f % 4096 : ℕ)) + q * ((f % 4096 : ℕ) * (f % 4096 : ℕ)) ∧
    0 ≤ n0 * 1048576 + n * (1024 * (f / 4096 : ℕ)) + q * ((f / 4096 : ℕ) * (f / 4096 : ℕ)))

theorem poly_ok {n0 n q : ℤ} {f : ℕ} (h : polyOK n0 n q f = true) {x : ℝ} (hx : InF f x) (x3 : x ≤ 3) : 0 ≤ (n0 : ℝ) + n * x + q * x ^ 2 := by
  obtain ⟨s, a, b⟩ := of_decide_eq_true h
  obtain ⟨h1, h2⟩ := hx
  generalize f % 4096 = lo' at *
  generalize f / 4096 = hi' at *
  have h2 : 1024 * x ≤ (hi' : ℝ) := by
    rcases h2 with h2 | h2
    · rw [h2]; push_cast; linarith
    · exact h2
  have a := Int.cast_nonneg (R := ℝ) a
  have b := Int.cast_nonneg (R := ℝ) b
  push_cast at a b
  have l0 : (0 : ℝ) ≤ (lo' : ℝ) := Nat.cast_nonneg _
  generalize (lo' : ℝ) = lo at *
  generalize (hi' : ℝ) = hi at *
  set y := 1024 * x with hy
  have key : 0 ≤ (n0 : ℝ) * 1048576 + n * (1024 * y) + q * (y * y) := by
    rcases le_or_gt q 0 with q0 | q0
    · -- concave
      have q' : (q : ℝ) ≤ 0 := by exact_mod_cast q0
      rcases eq_or_lt_of_le (h1.trans h2) with e | e
      · have : y = lo := le_antisymm (e ▸ h2) h1
        rw [this]; exact a
      · have c1 := mul_nonneg a (sub_nonneg.mpr h2)
        have c2 := mul_nonneg b (sub_nonneg.mpr h1)
        have c3 := mul_nonneg (mul_nonneg (neg_nonneg.mpr q') (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2))) (sub_pos.mpr e).le
        have c4 : 0 ≤ ((n0 : ℝ) * 1048576 + n * (1024 * y) + q * (y * y)) * (hi - lo) := by nlinarith
        exact nonneg_of_mul_nonneg_left c4 (sub_pos.mpr e)
    · -- increasing
      have n' : (0 : ℝ) ≤ n := by exact_mod_cast s.resolve_right (not_le.mpr q0)
      have q' : (0 : ℝ) ≤ q := by exact_mod_cast q0.le
      have e1 := mul_le_mul_of_nonneg_left h1 n'
      have e2 := mul_le_mul_of_nonneg_left (mul_self_le_mul_self l0 h1) q'
      nlinarith
  have : ((n0 : ℝ) + n * x + q * x ^ 2) * 1048576 = n0 * 1048576 + n * (1024 * y) + q * (y * y) := by rw [hy]; ring
  nlinarith

/-- the coordinate of an edge is below 3 -/
theorem edge_lt {N : ℕ} {A : Hull27.Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (mt : Metric A c0 Y R g) {x u : Fin N}
    (e : A.edge x u) : xc c0 ⟪Y x, Y u⟫ ≤ 3 := by
  have c := mt.R_cos x u e
  have p := Real.sin_sq_add_cos_sq (R x u)
  have q := Real.sin_sq_add_cos_sq (g x u)
  have a : (Real.sin (R x u) * Real.sin (g x u)) ^ 2 ≤ 1 - c0 ^ 2 := by
    rw [mul_pow]
    have a1 : Real.sin (R x u) ^ 2 ≤ 1 - c0 ^ 2 := by nlinarith
    have a2 : Real.sin (g x u) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos (g x u))]
    nlinarith [sq_nonneg (Real.sin (R x u)), sq_nonneg (Real.sin (g x u))]
  unfold xc
  rw [mt.prod x u e, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### One certificate for one box -/
/-- the integers of a certificate; `n0 + n x + q x ^ 2`: multiplier of the edge, `b`: transfer -/
structure Wts4 (N : ℕ) where
  w : Fin N → ℤ
  n0 : Fin N → Fin N → ℤ
  n : Fin N → Fin N → ℤ
  q : Fin N → Fin N → ℤ
  b : Fin N → Fin N → ℤ
namespace Wts4
variable {N : ℕ} (W : Wts4 N)
/-- the function of the dart `x u` -/
def f (x u : Fin N) : ℤ × ℤ × ℤ × ℤ := (W.w x + W.w u + W.n0 x u, W.n x u, W.q x u, W.b x u)
structure Sym : Prop where
  n0 : ∀ x u, W.n0 u x = W.n0 x u
  n : ∀ x u, W.n u x = W.n x u
  q : ∀ x u, W.q u x = W.q x u
  b : ∀ x u, x ≠ u → W.b u x = - W.b x u
/-- the test of the multiplier, only for `x < u` -/
def pos (B : Fin N → Fin N → ℕ) (x u : Fin N) : Prop := x < u → polyOK (W.n0 x u) (W.n x u) (W.q x u) (B x u) = true
end Wts4

/-- **The inequality of one certificate in a box.** `B x u`: the field of the edge; `M`: the bounds of the triples. -/
theorem box_cert {N : ℕ} {A : Hull27.Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)} {l : List (Triple N)} (h0 : 0 ≤ c0) (h1 : c0 < 1)
    (S : Shows A s l) (r : A.Regular) (mt : Metric A c0 Y R g) (sep : Sep c0 Y) {W : Wts4 N} (sy : W.Sym) {B : Fin N → Fin N → ℕ}
    (X : ∀ f ∈ l, InF (B f.1 f.2.1) (xc c0 ⟪Y (s f.1), Y (s f.2.1)⟫) ∧ InF (B f.2.1 f.2.2) (xc c0 ⟪Y (s f.2.1), Y (s f.2.2)⟫) ∧ InF (B f.2.2 f.1) (xc c0 ⟪Y (s f.2.2), Y (s f.1)⟫))
    (pos : ∀ f ∈ l, W.pos B f.1 f.2.1 ∧ W.pos B f.2.1 f.2.2 ∧ W.pos B f.2.2 f.1) (M : Triple N → ℤ)
    (bd : ∀ t ∈ l, BoxBound c0 (B t.1 t.2.1) (B t.2.1 t.2.2) (B t.2.2 t.1) (W.f t.1 t.2.1) (W.f t.2.1 t.2.2) (W.f t.2.2 t.1) (M t)) :
    2 * Real.pi * ((∑ x, W.w x : ℤ) : ℝ) ≤ (((l.map M).sum : ℤ) : ℝ) / 2 ^ 16 := by
  classical
  -- an edge is a side of a triple
  have get : ∀ x u, A.edge (s x) (s u) → InF (B x u) (xc c0 ⟪Y (s x), Y (s u)⟫) ∧ W.pos B x u := by
    intro x u ed
    have cn := S.all _ _ ed
    simp only [Equiv.symm_apply_apply] at cn
    have mem := List.count_pos_iff.mp (by rw [cn]; norm_num : 0 < _)
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp mem
    obtain ⟨x1, x2, x3⟩ := X f hf
    obtain ⟨p1, p2, p3⟩ := pos f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    · exact ⟨x1, p1⟩
    · exact ⟨x2, p2⟩
    · exact ⟨x3, p3⟩
  have po : ∀ x u, A.edge (s x) (s u) → 0 ≤ (W.n0 x u : ℝ) + W.n x u * xc c0 ⟪Y (s x), Y (s u)⟫ + W.q x u * xc c0 ⟪Y (s x), Y (s u)⟫ ^ 2 := by
    intro x u ed
    have ne : x ≠ u := fun h => r.ne ed (by rw [h])
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact poly_ok ((get x u ed).2 lt) (get x u ed).1 (edge_lt h0 h1 mt ed)
    · have ed' := r.rev ed
      have := poly_ok ((get u x ed').2 lt) (get u x ed').1 (edge_lt h0 h1 mt ed')
      rwa [sy.n0 x u, sy.n x u, sy.q x u, real_inner_comm] at this
  have a := S.basic r mt sep (fun x u t => InF (B x u) (xc c0 t) ∧ 0 ≤ (W.n0 x u : ℝ) + W.n x u * xc c0 t + W.q x u * xc c0 t ^ 2)
    (fun x u ed => ⟨(get x u ed).1, po x u ed⟩) (fun v => (W.w v : ℝ))
    (fun x u t => (W.n0 x u + W.n x u * xc c0 t + W.q x u * xc c0 t ^ 2) / 2) (fun x u t => W.b x u * xc c0 t)
    (fun x u t ht => by have := ht.2; linarith) (fun x u t => by simp only [sy.n0 x u, sy.n x u, sy.q x u]) (fun t => (M t : ℝ) / 2 ^ 16)
    (fun f hf R g0 g1 g2 t p0 p1 p2 => by
      have := bd f hf R g0 g1 g2 t p0.1 p1.1 p2.1
      refine le_trans (le_of_eq ?_) this
      have e (W' : ℝ) (k0 k1 k2 b : ℤ) (R g : ℝ) : phi W' ((k0 + k1 * xc c0 (prd R g) + k2 * xc c0 (prd R g) ^ 2) / 2) (b * xc c0 (prd R g)) R g
          = (W' + k0 + k1 * xs c0 R g + k2 * xs c0 R g ^ 2) * om R g + b * xs c0 R g := by unfold phi xs xc; ring
      rw [e, e, e]
      unfold side Wts4.f
      push_cast; ring)
  have b0 := S.sum_anti r (fun x u => (W.b x u : ℝ) * xc c0 ⟪Y (s x), Y (s u)⟫) (fun x u ne => by rw [sy.b x u ne, real_inner_comm]; push_cast; ring)
  have k1 : ∀ K : List (Triple N), (K.map fun t => (M t : ℝ) / 2 ^ 16).sum = (((K.map M).sum : ℤ) : ℝ) / 2 ^ 16 := by
    intro K; induction K with
    | nil => simp
    | cons x K ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.cast_add]; ring
  rw [k1, b0, add_zero] at a
  push_cast at a ⊢
  exact a

/-- the last test: `w` the sum of the weights, `m` the sum of the bounds -/
def gapOK (w m : ℤ) : Bool := decide (m * 10000000000 < w * (if 0 ≤ w then 4117748322795520 else 4117748322926592))
theorem gapOK_out {w m : ℤ} (h : gapOK w m = true) : (m : ℝ) / 2 ^ 16 < 2 * Real.pi * w := by
  have h := of_decide_eq_true h
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  rw [div_lt_iff₀ (by norm_num)]
  split_ifs at h with s
  · have h : (m : ℝ) * 10000000000 < w * 4117748322795520 := by exact_mod_cast h
    have s : (0 : ℝ) ≤ w := by exact_mod_cast s
    nlinarith
  · have h : (m : ℝ) * 10000000000 < w * 4117748322926592 := by exact_mod_cast h
    have s : (w : ℝ) < 0 := by exact_mod_cast not_le.mp s
    nlinarith

/-- **One certificate excludes one box**, for any packing: `w`, `n0`, `n`, `q`, `b` are read from the certificate, `M` are the bounds of the triples of `F` in their order.
Conclusion as in `oneB_sound`. -/
theorem box_out {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) {N : ℕ} [NeZero N] {F Z : ℕ} {w : ℕ → ℤ} {n0 n q b : ℕ → ℕ → ℤ} (s0 : ∀ x u, n0 u x = n0 x u)
    (s1 : ∀ x u, n u x = n x u) (s2 : ∀ x u, q u x = q x u) (s3 : ∀ x u, x ≠ u → b u x = - b x u) {M : List ℤ} (len : M.length = (triples N F).length)
    (bd : ∀ p ∈ (triples N F).zip M, BoxBound c0 (fld Z (ix p.1.1 p.1.2.1)) (fld Z (ix p.1.2.1 p.1.2.2)) (fld Z (ix p.1.2.2 p.1.1))
      (w p.1.1 + w p.1.2.1 + n0 p.1.1 p.1.2.1, n p.1.1 p.1.2.1, q p.1.1 p.1.2.1, b p.1.1 p.1.2.1)
      (w p.1.2.1 + w p.1.2.2 + n0 p.1.2.1 p.1.2.2, n p.1.2.1 p.1.2.2, q p.1.2.1 p.1.2.2, b p.1.2.1 p.1.2.2)
      (w p.1.2.2 + w p.1.1 + n0 p.1.2.2 p.1.1, n p.1.2.2 p.1.1, q p.1.2.2 p.1.1, b p.1.2.2 p.1.1) p.2)
    (pos : ∀ t ∈ triples N F, ∀ p ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)], (p.1 : ℕ) < p.2 → polyOK (n0 p.1 p.2) (n p.1 p.2) (q p.1 p.2) (fld Z (ix p.1 p.2)) = true)
    (gap : gapOK (∑ x ∈ Finset.range N, w x) M.sum = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N)) (sep : Sep c0 Y) :
    ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c0 Y R g ∧ Shows A s (triples N F) ∧ InX c0 (triples N F) Z (Y ∘ s) := by
  classical
  rintro ⟨A, R, g, r, mt, S, X⟩
  set L := (triples N F).zip M with hL
  have fs : L.map Prod.fst = triples N F := List.map_fst_zip len.ge
  have sn : L.map Prod.snd = M := List.map_snd_zip len.le
  have nd : (L.map Prod.fst).Nodup := by rw [fs]; exact S.nodup
  let W : Wts4 N := ⟨fun x => w x, fun x u => n0 x u, fun x u => n x u, fun x u => q x u, fun x u => b x u⟩
  have sy : W.Sym := ⟨fun x u => s0 _ _, fun x u => s1 _ _, fun x u => s2 _ _, fun x u ne => s3 _ _ fun h => ne (Fin.ext h)⟩
  have a := box_cert (W := W) (B := fun x u => fld Z (ix x u)) h0 h1 S r mt sep sy X
    (fun f hf => ⟨fun lt => pos f hf (f.1, f.2.1) (by simp) lt, fun lt => pos f hf (f.2.1, f.2.2) (by simp) lt, fun lt => pos f hf (f.2.2, f.1) (by simp) lt⟩) (getZ L) (fun t ht => by
      rw [← fs] at ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      rw [getZ_mem nd hp]
      exact bd p hp)
  have e : ((triples N F).map (getZ L)).sum = M.sum := by
    conv_rhs => rw [← sn]
    rw [← fs, List.map_map]
    exact congrArg _ (List.map_congr_left fun p hp => getZ_mem nd hp)
  rw [e, show (∑ x, W.w x) = ∑ x ∈ Finset.range N, w x from Fin.sum_univ_eq_sum_range w N] at a
  exact absurd (gapOK_out gap) (not_lt.mpr a)

end Tammes.CertK

import Tammes.LocUnique
import Tammes.LocHoleK

/-! # Local uniqueness, part 10: the last face around a vertex

`closing`: the angles of the known faces around `v` from `q` to `p` have the sum `S`; then `⟪p, q⟫ - ⟪v, p⟫ ⟪v, q⟫ = U cos S` and the determinant of `v p q` is
`- U sin S`. `Step.sound`: the change of `⟪p, q⟫` and the orientation of `v p q` from the changes of the known edges. -/

noncomputable section
namespace Tammes.Loc
open Real ComplexConjugate
open scoped RealInnerProductSpace

theorem closing {ι : Type*} {Z : ι → V} (hZ : ∀ i, ‖Z i‖ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) (v p q : ι) (l : List ι)
    (hp : 0 < 1 - ⟪Z v, Z p⟫ ^ 2) (hq : 0 < 1 - ⟪Z v, Z q⟫ ^ 2) (h : ∀ g ∈ arcs p q l, 0 < e * det3 (Z v) (Z g.1) (Z g.2)) :
    ⟪Z p, Z q⟫ - ⟪Z v, Z p⟫ * ⟪Z v, Z q⟫ = √((1 - ⟪Z v, Z p⟫ ^ 2) * (1 - ⟪Z v, Z q⟫ ^ 2)) *
        cos ((arcs p q l).map fun g => angle ⟪Z g.1, Z g.2⟫ ⟪Z v, Z g.1⟫ ⟪Z v, Z g.2⟫).sum ∧
      e * det3 (Z v) (Z p) (Z q) = -(√((1 - ⟪Z v, Z p⟫ ^ 2) * (1 - ⟪Z v, Z q⟫ ^ 2)) *
        sin ((arcs p q l).map fun g => angle ⟪Z g.1, Z g.2⟫ ⟪Z v, Z g.1⟫ ⟪Z v, Z g.2⟫).sum) := by
  obtain ⟨ζ, hz⟩ := frame (hZ v) he
  have tele : ∀ (l : List ι) (x : ι), (∀ g ∈ arcs p x l, 0 < e * det3 (Z v) (Z g.1) (Z g.2)) →
      ((((arcs p x l).map fun g => angle ⟪Z g.1, Z g.2⟫ ⟪Z v, Z g.1⟫ ⟪Z v, Z g.2⟫).sum : ℝ) : Real.Angle)
        = ((ζ (Z p)).arg : Real.Angle) - ((ζ (Z x)).arg : Real.Angle) := by
    intro l
    induction l with
    | nil =>
      intro x hx
      simp only [arcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (angle_coe (hZ x) (hZ p) hz (hx (x, p) (by simp [arcs]))).2.2.2.1
    | cons y l ih =>
      intro x hx
      simp only [arcs, List.map_cons, List.sum_cons, Real.Angle.coe_add]
      rw [ih y fun p hp => hx p (by simp [arcs, hp]), (angle_coe (hZ x) (hZ y) hz (hx (x, y) (by simp [arcs]))).2.2.2.1]
      abel
  have t := tele l q h
  generalize ((arcs p q l).map fun g => angle ⟪Z g.1, Z g.2⟫ ⟪Z v, Z g.1⟫ ⟪Z v, Z g.2⟫).sum = T at t ⊢
  have nrm (x : V) (hx : ‖x‖ = 1) : ‖ζ x‖ ^ 2 = 1 - ⟪Z v, x⟫ ^ 2 := by
    have h := congrArg Complex.re (hz x x)
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    have h' : ‖ζ x‖ ^ 2 = ⟪x, x⟫ - ⟪Z v, x⟫ * ⟪Z v, x⟫ := h
    rw [h', real_inner_self_eq_norm_sq, hx]; ring
  have ne (x : V) (hx : ‖x‖ = 1) (g : 0 < 1 - ⟪Z v, x⟫ ^ 2) : ζ x ≠ 0 := fun h0 => by
    have := nrm x hx
    rw [h0, norm_zero] at this; linarith
  have w := hz (Z q) (Z p)
  have n : ‖ζ (Z p) * conj (ζ (Z q))‖ = √((1 - ⟪Z v, Z p⟫ ^ 2) * (1 - ⟪Z v, Z q⟫ ^ 2)) := by
    rw [norm_mul, Complex.norm_conj, ← nrm _ (hZ p), ← nrm _ (hZ q), ← mul_pow, sqrt_sq (by positivity)]
  have ar : ((ζ (Z p) * conj (ζ (Z q))).arg : Real.Angle) = (T : Real.Angle) := by
    rw [t, Complex.arg_mul_coe_angle (ne _ (hZ p) hp) (by rw [ne_eq, map_eq_zero]; exact ne _ (hZ q) hq), Complex.arg_conj_coe_angle, sub_eq_add_neg]
  have co : cos (ζ (Z p) * conj (ζ (Z q))).arg = cos T := by rw [← Real.Angle.cos_coe, ar, Real.Angle.cos_coe]
  have si : sin (ζ (Z p) * conj (ζ (Z q))).arg = sin T := by rw [← Real.Angle.sin_coe, ar, Real.Angle.sin_coe]
  rw [← n, ← co, ← si, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, w]
  constructor
  · show _ = ⟪Z q, Z p⟫ - ⟪Z v, Z q⟫ * ⟪Z v, Z p⟫
    rw [real_inner_comm]; ring
  · show _ = -(e * det3 (Z v) (Z q) (Z p))
    unfold det3; ring

namespace K

theorem imul_sound {a b : Iv} {s t : ℝ} (ha : (a.lo : ℝ) ≤ s ∧ s ≤ a.hi) (hb : (b.lo : ℝ) ≤ t ∧ t ≤ b.hi) :
    ((imul a b).lo : ℝ) ≤ s * t ∧ s * t ≤ (imul a b).hi := by
  have l1 := mn_le (mn (a.lo * b.lo) (a.lo * b.hi)) (mn (a.hi * b.lo) (a.hi * b.hi))
  have l2 := mn_le (a.lo * b.lo) (a.lo * b.hi)
  have l3 := mn_le (a.hi * b.lo) (a.hi * b.hi)
  have g1 := le_mx (mx (a.lo * b.lo) (a.lo * b.hi)) (mx (a.hi * b.lo) (a.hi * b.hi))
  have g2 := le_mx (a.lo * b.lo) (a.lo * b.hi)
  have g3 := le_mx (a.hi * b.lo) (a.hi * b.hi)
  have p1 : ((imul a b).lo : ℝ) ≤ a.lo * b.lo := by exact_mod_cast l1.1.trans l2.1
  have p2 : ((imul a b).lo : ℝ) ≤ a.lo * b.hi := by exact_mod_cast l1.1.trans l2.2
  have p3 : ((imul a b).lo : ℝ) ≤ a.hi * b.lo := by exact_mod_cast l1.2.trans l3.1
  have p4 : ((imul a b).lo : ℝ) ≤ a.hi * b.hi := by exact_mod_cast l1.2.trans l3.2
  have q1 : (a.lo * b.lo : ℝ) ≤ (imul a b).hi := by exact_mod_cast g2.1.trans g1.1
  have q2 : (a.lo * b.hi : ℝ) ≤ (imul a b).hi := by exact_mod_cast g2.2.trans g1.1
  have q3 : (a.hi * b.lo : ℝ) ≤ (imul a b).hi := by exact_mod_cast g3.1.trans g1.2
  have q4 : (a.hi * b.hi : ℝ) ≤ (imul a b).hi := by exact_mod_cast g3.2.trans g1.2
  obtain ⟨x, x0, x1, rfl⟩ := between ha.1 ha.2
  obtain ⟨y, y0, y1, rfl⟩ := between hb.1 hb.2
  have w1 := mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr y1)
  have w2 := mul_nonneg (sub_nonneg.mpr x1) y0
  have w3 := mul_nonneg x0 (sub_nonneg.mpr y1)
  have w4 := mul_nonneg x0 y0
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left p1 w1, mul_le_mul_of_nonneg_left p2 w2, mul_le_mul_of_nonneg_left p3 w3, mul_le_mul_of_nonneg_left p4 w4]
  · nlinarith [mul_le_mul_of_nonneg_left q1 w1, mul_le_mul_of_nonneg_left q2 w2, mul_le_mul_of_nonneg_left q3 w3, mul_le_mul_of_nonneg_left q4 w4]

theorem slope_sound {x y z : Iv} (h : slopeOk x y z = true) (wa wb wc : Int) {a b c : ℝ} (ha : In x a) (hb : In y b) (hc : In z c) :
    Good a b c ∧ ((slope x y z wa wb wc).lo : ℝ) ≤ F wa wb wc a b c * u ^ 2 ∧ F wa wb wc a b c * u ^ 2 ≤ (slope x y z wa wb wc).hi :=
  cell_sound wa wb wc (na := 0) (nb := 0) (nc := 0) h ha hb hc

section corner
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- the angle at the corner `k` -/
def ang (Z : ℕ → V) (k : Cor) : ℝ := angle (ip Z k.b k.c) (ip Z k.a k.b) (ip Z k.a k.c)

theorem Val.full {k : Cor} (v : Val Con X Y k) (ok : cornerOk k = true) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    In (full k.x k.dx) (ip X k.b k.c + s * del X Y k.b k.c) ∧ In (full k.y k.dy) (ip X k.a k.b + s * del X Y k.a k.b) ∧
      In (full k.z k.dz) (ip X k.a k.c + s * del X Y k.a k.c) := by
  unfold cornerOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, i1⟩, i2⟩, i3⟩, d⟩ := ok
  exact ⟨full_sound z1 v.x v.dx s0 s1, full_sound z2 v.y v.dy s0 s1, full_sound z3 v.z v.dz s0 s1⟩

theorem turn_sound {k : Cor} (v : Val Con X Y k) (ok : turnOk k = true) :
    ((turn k).lo : ℝ) ≤ (ang Y k - ang X k) * u ^ 3 ∧ (ang Y k - ang X k) * u ^ 3 ≤ (turn k).hi := by
  unfold turnOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨co, k1⟩, k2⟩, k3⟩ := ok
  have dl (i j : ℕ) (s : ℝ) : HasDerivAt (fun s => ip X i j + s * del X Y i j) (del X Y i j) s :=
    (((hasDerivAt_id' s).mul_const _).const_add _).congr_deriv (one_mul _)
  let f (s : ℝ) := angle (ip X k.b k.c + s * del X Y k.b k.c) (ip X k.a k.b + s * del X Y k.a k.b) (ip X k.a k.c + s * del X Y k.a k.c)
  let f' (s : ℝ) := F 1 0 0 (ip X k.b k.c + s * del X Y k.b k.c) (ip X k.a k.b + s * del X Y k.a k.b) (ip X k.a k.c + s * del X Y k.a k.c) * del X Y k.b k.c
    + F 0 0 1 (ip X k.a k.c + s * del X Y k.a k.c) (ip X k.b k.c + s * del X Y k.b k.c) (ip X k.a k.b + s * del X Y k.a k.b) * del X Y k.a k.c
    + F 0 1 0 (ip X k.a k.b + s * del X Y k.a k.b) (ip X k.a k.c + s * del X Y k.a k.c) (ip X k.b k.c + s * del X Y k.b k.c) * del X Y k.a k.b
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt f (f' s) s := by
    have a := v.full co hs.1 hs.2
    have g := (slope_sound k1 1 0 0 a.1 a.2.1 a.2.2).1
    have := face_deriv (s := s) 1 0 0 (dl k.b k.c s) (dl k.a k.c s) (dl k.a k.b s) g
    simpa only [one_mul, zero_mul, add_zero] using this
  obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => hd x (Set.Ioo_subset_Icc_self hx)
  have hs' := Set.Ioo_subset_Icc_self hs
  have a := v.full co hs'.1 hs'.2
  have c1 := (slope_sound k1 1 0 0 a.1 a.2.1 a.2.2).2
  have c2 := (slope_sound k2 0 1 0 a.2.1 a.2.2 a.1).2
  have c3 := (slope_sound k3 0 0 1 a.2.2 a.1 a.2.1).2
  have e0 : f 0 = ang X k := by simp only [f, ang, zero_mul, add_zero]
  have e1 : f 1 = ang Y k := by simp only [f, ang, one_mul, del, add_sub_cancel]
  rw [e0, e1, sub_zero, div_one] at e
  have d1 := imul_sound c1 v.dx
  have d2 := imul_sound c2 v.dy
  have d3 := imul_sound c3 v.dz
  rw [← e]
  unfold turn iadd
  simp only [f']
  push_cast at d1 d2 d3 ⊢
  constructor <;> nlinarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]

theorem turns_sound : ∀ {ks : List Cor}, (∀ k ∈ ks, Val Con X Y k ∧ turnOk k = true) →
    ((turns ks).lo : ℝ) ≤ ((ks.map (ang Y)).sum - (ks.map (ang X)).sum) * u ^ 3 ∧ ((ks.map (ang Y)).sum - (ks.map (ang X)).sum) * u ^ 3 ≤ (turns ks).hi
  | [], _ => by simp [turns]
  | k :: l, h => by
    have a := turn_sound (h k List.mem_cons_self).1 (h k List.mem_cons_self).2
    have b := turns_sound fun k hk => h k (List.mem_cons_of_mem _ hk)
    unfold turns iadd
    simp only [List.map_cons, List.sum_cons]
    push_cast
    constructor <;> nlinarith [a.1, a.2, b.1, b.2]

theorem down_sound {t : Iv} {r : ℝ} (h : (t.lo : ℝ) ≤ r * u ^ 3 ∧ r * u ^ 3 ≤ t.hi) : In (down t) r := by
  have c : (0:Int) < sc * sc := by decide
  have h1 : (t.lo / (sc * sc)) * (sc * sc) ≤ t.lo := Int.ediv_mul_le _ c.ne'
  have h2 : (-t.hi / (sc * sc)) * (sc * sc) ≤ -t.hi := Int.ediv_mul_le _ c.ne'
  have h1' : ((t.lo / (sc * sc) : Int) : ℝ) * (u * u) ≤ t.lo := by rw [← sc_u]; exact_mod_cast h1
  have h2' : ((-t.hi / (sc * sc) : Int) : ℝ) * (u * u) ≤ -t.hi := by rw [← sc_u]; exact_mod_cast h2
  have u2 : 0 < u * u := mul_pos u_pos u_pos
  unfold In down
  push_cast
  constructor
  · refine le_of_mul_le_mul_right ?_ u2; nlinarith [h.1]
  · refine le_of_mul_le_mul_right ?_ u2; nlinarith [h.2]
end corner

/-- turning by `δ` -/
theorem swing {a b UX UY SX SY qX rX qY rY : ℝ} (hX : UX ≠ 0) (h1 : qX = UX * cos SX) (h2 : rX = -(UX * sin SX)) (h3 : qY = UY * cos SY) (h4 : rY = -(UY * sin SY))
    (ha : a = cos (SY - SX)) (hb : b = sin (SY - SX)) : qY = UY / UX * (qX * a + rX * b) ∧ rY = UY / UX * (rX * a - qX * b) := by
  have e : SY = SX + (SY - SX) := by ring
  rw [e, cos_add, ← ha, ← hb] at h3
  rw [e, sin_add, ← ha, ← hb] at h4
  constructor
  · rw [h3, h1, h2]; field_simp; ring
  · rw [h4, h1, h2]; field_simp; ring

/-- sine and cosine of a small angle -/
theorem small {d m : ℝ} (h : |d| ≤ m) (hm : m ^ 2 < 2) : 1 - m ^ 2 / 2 ≤ cos d ∧ cos d ≤ 1 ∧ min d 0 ≤ sin d ∧ sin d ≤ max d 0 ∧ |sin d| ≤ m := by
  have m0 := (abs_nonneg d).trans h
  have d2 : d ^ 2 ≤ m ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have dpi : |d| ≤ π := by
    have : |d| < 2 := by by_contra! q; nlinarith [sq_abs d]
    linarith [pi_gt_three]
  have dl := abs_le.mp dpi
  refine ⟨by linarith [one_sub_sq_div_two_le_cos (x := d)], cos_le_one d, ?_, ?_, (abs_sin_le_abs (x := d)).trans h⟩
  · rcases le_total 0 d with q | q
    · rw [min_eq_right q]; exact sin_nonneg_of_nonneg_of_le_pi q dl.2
    · rw [min_eq_left q]
      have := sin_le (neg_nonneg.mpr q); rw [sin_neg] at this; linarith
  · rcases le_total 0 d with q | q
    · rw [max_eq_left q]; exact sin_le q
    · rw [max_eq_right q]; exact sin_nonpos_of_nonpos_of_neg_pi_le q dl.1

theorem mn_cast (a b : Int) : ((mn a b : Int) : ℝ) = min (a:ℝ) b := by
  unfold mn; split
  · next h => rw [le_iff] at h; rw [min_eq_left]; exact_mod_cast h
  · next h => rw [← Bool.not_eq_true, le_iff] at h; rw [min_eq_right]; exact_mod_cast (not_le.mp h).le
theorem mx_cast (a b : Int) : ((mx a b : Int) : ℝ) = max (a:ℝ) b := by
  unfold mx; split
  · next h => rw [le_iff] at h; rw [max_eq_right]; exact_mod_cast h
  · next h => rw [← Bool.not_eq_true, le_iff] at h; rw [max_eq_left]; exact_mod_cast (not_le.mp h).le

/-- the turn: cosine and sine from the integers `m`, `c0`, `e` -/
theorem Step.turn_sound {s : Step} {d : ℝ} (h : In s.e d) (h0 : 0 < s.c0) : (s.c0 : ℝ) ≤ cos d * u ∧ cos d ≤ 1 ∧ 0 ≤ cos d ∧
    ((mn s.e.lo 0 : Int) : ℝ) ≤ sin d * u ∧ sin d * u ≤ (mx s.e.hi 0 : Int) ∧ |sin d| * u ≤ s.m := by
  have u0 := u_pos
  have m1 := le_mx (-s.e.lo) s.e.hi
  have m1' : (-(s.e.lo : ℝ)) ≤ s.m := by exact_mod_cast m1.1
  have m2' : (s.e.hi : ℝ) ≤ s.m := by exact_mod_cast m1.2
  have dm : |d| ≤ s.m / u := by
    rw [le_div_iff₀ u0]
    calc |d| * u = |d * u| := by rw [abs_mul, abs_of_pos u0]
      _ ≤ s.m := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have c1 : (-(s.m * s.m)) / (2 * sc) * (2 * sc) ≤ -(s.m * s.m) := Int.ediv_mul_le _ (by decide)
  have c2 : s.c0 * (2 * sc) ≤ 2 * (sc * sc) - s.m * s.m := by unfold Step.c0; rw [add_mul]; linarith
  have c3 : (s.c0 : ℝ) * (2 * u) ≤ 2 * (u * u) - s.m * s.m := by rw [← sc_u]; exact_mod_cast c2
  have c4 : (0:ℝ) < s.c0 := by exact_mod_cast h0
  have c5 : (s.c0 : ℝ) ≤ (1 - (s.m / u) ^ 2 / 2) * u := by
    refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 2 * u)
    refine c3.trans_eq ?_; field_simp
  have m2 : ((s.m : ℝ) / u) ^ 2 < 2 := by
    have : 0 < (1 - ((s.m : ℝ) / u) ^ 2 / 2) * u := c4.trans_le c5
    have := pos_of_mul_pos_left this u0.le
    linarith
  obtain ⟨a1, a2, a3, a4, a5⟩ := small dm m2
  have c6 : (s.c0 : ℝ) ≤ cos d * u := c5.trans (mul_le_mul_of_nonneg_right a1 u0.le)
  refine ⟨c6, a2, ?_, ?_, ?_, by rwa [le_div_iff₀ u0] at a5⟩
  · by_contra! n; nlinarith
  · rw [mn_cast]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right a3 u0.le)
    rw [min_mul_of_nonneg _ _ u0.le, zero_mul]
    push_cast
    exact min_le_min_right _ h.1
  · rw [mx_cast]
    refine (mul_le_mul_of_nonneg_right a4 u0.le).trans ?_
    rw [max_mul_of_nonneg _ _ u0.le, zero_mul]
    push_cast
    exact max_le_max_right _ h.2

/-- a square of a length factor, in units -/
theorem one_sub_le {t : Iv} {r : ℝ} (l0 : 0 < t.lo) (h : In t r) (h1 : t.hi < sc) :
    (sq t.hi : ℝ) ≤ (1 - r ^ 2) * u ^ 2 ∧ (1 - r ^ 2) * u ^ 2 ≤ sq t.lo ∧ (0:ℝ) < sq t.hi := by
  have l0' : (0:ℝ) < t.lo := by exact_mod_cast l0
  have h1' : (t.hi : ℝ) < u := by rw [← sc_u]; exact_mod_cast h1
  have p : 0 < r * u := l0'.trans_le h.1
  have e (a : Int) : (sq a : ℝ) = u * u - a * a := by unfold sq; push_cast; rw [sc_u]
  rw [e, e]
  have s1 := mul_self_le_mul_self l0'.le h.1
  have s2 := mul_self_le_mul_self p.le h.2
  have s3 := mul_self_lt_mul_self (p.le.trans h.2) h1'
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

theorem ratio_lo {a A B UX UY : ℝ} (a0 : 0 < a) (h : a * a * A ≤ u * u * B) (h1 : UX ^ 2 * u ^ 4 ≤ A) (h2 : B ≤ UY ^ 2 * u ^ 4) (pX : 0 < UX) (pY : 0 < UY) :
    a ≤ UY / UX * u := by
  have u0 := u_pos
  have u4 : 0 < u ^ 4 := by positivity
  have : (a * UX) ^ 2 ≤ (u * UY) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ u4
    calc (a * UX) ^ 2 * u ^ 4 = a * a * (UX ^ 2 * u ^ 4) := by ring
      _ ≤ a * a * A := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ u * u * B := h
      _ ≤ u * u * (UY ^ 2 * u ^ 4) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have := (le_abs_self _).trans (abs_le_of_sq_le_sq this (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ pX]; linarith

theorem ratio_hi {a A B UX UY : ℝ} (a0 : 0 < a) (h : u * u * B ≤ a * a * A) (h1 : A ≤ UX ^ 2 * u ^ 4) (h2 : UY ^ 2 * u ^ 4 ≤ B) (pX : 0 < UX) :
    UY / UX * u ≤ a := by
  have u0 := u_pos
  have u4 : 0 < u ^ 4 := by positivity
  have : (u * UY) ^ 2 ≤ (a * UX) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ u4
    calc (u * UY) ^ 2 * u ^ 4 = u * u * (UY ^ 2 * u ^ 4) := by ring
      _ ≤ u * u * B := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ a * a * A := h
      _ ≤ a * a * (UX ^ 2 * u ^ 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have := (le_abs_self _).trans (abs_le_of_sq_le_sq this (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ pX]; linarith

/-- the change of `x - y z` with length factor 1 -/
theorem Step.w_sound {s : Step} {q co r si : ℝ} (ru : 0 < r * u) (R2 : r * u ≤ s.r2) (q1 : (s.q.lo : ℝ) ≤ q * u ^ 2) (q2 : q * u ^ 2 ≤ s.q.hi)
    (t1 : (s.c0 : ℝ) ≤ co * u) (t2 : co ≤ 1) (t3 : 0 ≤ co) (t4 : ((mn s.e.lo 0 : Int) : ℝ) ≤ si * u) (t5 : si * u ≤ (mx s.e.hi 0 : Int)) :
    (s.w.lo : ℝ) ≤ (q * co + r * si) * u ^ 3 ∧ (q * co + r * si) * u ^ 3 ≤ s.w.hi := by
  have u0 := u_pos
  have cu : co * u ≤ u := by nlinarith only [t2, u0]
  have n1' : ((mn s.e.lo 0 : Int) : ℝ) ≤ 0 := by exact_mod_cast (mn_le s.e.lo 0).2
  have n2' : (0:ℝ) ≤ (mx s.e.hi 0 : Int) := by exact_mod_cast (le_mx s.e.hi 0).2
  have v1 : (s.r2 : ℝ) * (mn s.e.lo 0 : Int) ≤ (r * u) * (si * u) :=
    (mul_le_mul_of_nonpos_right R2 n1').trans (mul_le_mul_of_nonneg_left t4 ru.le)
  have v2 : (r * u) * (si * u) ≤ (s.r2 : ℝ) * (mx s.e.hi 0 : Int) :=
    (mul_le_mul_of_nonneg_left t5 ru.le).trans (mul_le_mul_of_nonneg_right R2 n2')
  have cu0 : 0 ≤ co * u := mul_nonneg t3 u0.le
  have v3 : ((mn (s.q.lo * sc) (s.q.lo * s.c0) : Int) : ℝ) ≤ (q * u ^ 2) * (co * u) := by
    rw [mn_cast]; push_cast; rw [sc_u]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right q1 cu0)
    rcases le_total 0 (s.q.lo : ℝ) with h | h
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left t1 h)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonpos_left cu h)
  have v4 : (q * u ^ 2) * (co * u) ≤ ((mx (s.q.hi * sc) (s.q.hi * s.c0) : Int) : ℝ) := by
    rw [mx_cast]; push_cast; rw [sc_u]
    refine (mul_le_mul_of_nonneg_right q2 cu0).trans ?_
    rcases le_total 0 (s.q.hi : ℝ) with h | h
    · exact (mul_le_mul_of_nonneg_left cu h).trans (le_max_left _ _)
    · exact (mul_le_mul_of_nonpos_left t1 h).trans (le_max_right _ _)
  have v1' := mul_le_mul_of_nonneg_right v1 u0.le
  have v2' := mul_le_mul_of_nonneg_right v2 u0.le
  have e : (q * co + r * si) * u ^ 3 = (q * u ^ 2) * (co * u) + (r * u) * (si * u) * u := by ring
  rw [e]
  unfold Step.w
  push_cast
  rw [sc_u]
  exact ⟨add_le_add v3 v1', add_le_add v4 v2'⟩

/-- the change of the edge -/
theorem Step.edge_sound {s : Step} (ed : s.edgeOk = true) {xX xY yY zY ρ W : ℝ} (x0 : In s.k.x xX) (y1 : In (full s.k.y s.k.dy) yY) (z1 : In (full s.k.z s.k.dz) zY)
    (P : (s.o1 : ℝ) ≤ ρ * u ∧ ρ * u ≤ s.o2) (hW : (s.w.lo : ℝ) ≤ W * u ^ 3 ∧ W * u ^ 3 ≤ s.w.hi) (h1 : xY - yY * zY = ρ * W) : In s.k.dx (xY - xX) := by
  have u0 := u_pos
  have V := imul_sound y1 z1
  have T := imul_sound (a := ⟨s.o1, s.o2⟩) (b := s.w) P hW
  unfold Step.edgeOk at ed
  simp only [Bool.and_eq_true, le_iff] at ed
  obtain ⟨e1, e2⟩ := ed
  have e1' : ((s.k.x.hi : ℝ) + s.k.dx.lo) * (u * u * u) ≤ (imul (full s.k.y s.k.dy) (full s.k.z s.k.dz)).lo * (u * u) + (imul ⟨s.o1, s.o2⟩ s.w).lo := by
    rw [← sc_u]; exact_mod_cast e1
  have e2' : ((imul (full s.k.y s.k.dy) (full s.k.z s.k.dz)).hi : ℝ) * (u * u) + (imul ⟨s.o1, s.o2⟩ s.w).hi ≤ (s.k.x.lo + s.k.dx.hi) * (u * u * u) := by
    rw [← sc_u]; exact_mod_cast e2
  have eq : xY * u * (u * u * u) = yY * u * (zY * u) * (u * u) + ρ * u * (W * u ^ 3) := by
    have : xY = yY * zY + ρ * W := by linarith only [h1]
    rw [this]; ring
  have u3 : 0 < u * u * u := by positivity
  have V1 := mul_le_mul_of_nonneg_right V.1 (mul_pos u0 u0).le
  have V2 := mul_le_mul_of_nonneg_right V.2 (mul_pos u0 u0).le
  have f1 : (s.k.x.hi : ℝ) + s.k.dx.lo ≤ xY * u := le_of_mul_le_mul_right (by rw [eq]; linarith only [e1', V1, T.1]) u3
  have f2 : xY * u ≤ (s.k.x.lo : ℝ) + s.k.dx.hi := le_of_mul_le_mul_right (by rw [eq]; linarith only [e2', V2, T.2]) u3
  unfold In
  rw [sub_mul]
  exact ⟨by linarith only [x0.2, f1], by linarith only [x0.1, f2]⟩

theorem Step.arith {s : Step} (dok : s.detOk = true) (sg : mx (-s.q.lo) s.q.hi * s.m < s.r1 * s.c0 * sc) (m0 : 0 ≤ s.m) (c0 : 0 < s.c0)
    (iy0 : inside s.k.y = true) (iz0 : inside s.k.z = true) (iy : inside (full s.k.y s.k.dy) = true) (iz : inside (full s.k.z s.k.dz) = true)
    {xX yX zX xY yY zY co si r rY UX UY : ℝ} (x0 : In s.k.x xX) (y0 : In s.k.y yX) (z0 : In s.k.z zX) (y1 : In (full s.k.y s.k.dy) yY) (z1 : In (full s.k.z s.k.dz) zY)
    (pUX : 0 < UX) (pUY : 0 < UY) (sX : UX ^ 2 = (1 - yX ^ 2) * (1 - zX ^ 2)) (sY : UY ^ 2 = (1 - yY ^ 2) * (1 - zY ^ 2)) (hr : 0 < r) (hD : r ^ 2 = D xX yX zX)
    (h1 : xY - yY * zY = UY / UX * ((xX - yX * zX) * co + r * si)) (h2 : rY = UY / UX * (r * co - (xX - yX * zX) * si))
    (t1 : (s.c0 : ℝ) ≤ co * u) (t2 : co ≤ 1) (t3 : 0 ≤ co) (t4 : ((mn s.e.lo 0 : Int) : ℝ) ≤ si * u) (t5 : si * u ≤ (mx s.e.hi 0 : Int)) (t6 : |si| * u ≤ s.m) :
    0 < rY ∧ (s.lenOk = true → s.edgeOk = true → In s.k.dx (xY - xX)) := by
  have u0 := u_pos
  unfold Step.detOk at dok
  simp only [Bool.and_eq_true, le_iff] at dok
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := dok
  have l1 := dlo_sound x0 y0 z0
  have l2 := dhi_sound x0 y0 z0
  have r1' : (0:ℝ) ≤ s.r1 := by exact_mod_cast r1
  have r3' : (0:ℝ) ≤ s.r2 := by exact_mod_cast r3
  have r2' : (s.r1 : ℝ) * s.r1 * u ≤ dlo s.k.x s.k.y s.k.z := by rw [← sc_u]; exact_mod_cast r2
  have r4' : (dhi s.k.x s.k.y s.k.z : ℝ) ≤ 4 * (s.r2 * s.r2 * u) := by rw [← sc_u]; exact_mod_cast r4
  rw [← hD] at l1 l2
  have ru : 0 < r * u := mul_pos hr u0
  have R1 : (s.r1 : ℝ) ≤ r * u := by
    have : (s.r1 : ℝ) ^ 2 ≤ (r * u) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ u0
      calc (s.r1 : ℝ) ^ 2 * u = s.r1 * s.r1 * u := by ring
        _ ≤ u ^ 3 * r ^ 2 := r2'.trans l1
        _ = _ := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq this ru.le)
  have R2 : r * u ≤ s.r2 := by
    have : (r * u) ^ 2 ≤ (s.r2 : ℝ) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (by positivity : (0:ℝ) < 4 * u)
      calc (r * u) ^ 2 * (4 * u) = 4 * (u ^ 3 * r ^ 2) := by ring
        _ ≤ 4 * (s.r2 * s.r2 * u) := l2.trans r4'
        _ = _ := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq this r3')
  have im := imul_sound y0 z0
  have q1 : (s.q.lo : ℝ) ≤ (xX - yX * zX) * u ^ 2 := by
    unfold Step.q; push_cast; rw [sc_u]
    have := mul_le_mul_of_nonneg_right x0.1 u0.le
    linarith [im.2]
  have q2 : (xX - yX * zX) * u ^ 2 ≤ s.q.hi := by
    unfold Step.q; push_cast; rw [sc_u]
    have := mul_le_mul_of_nonneg_right x0.2 u0.le
    linarith [im.1]
  generalize xX - yX * zX = q at *
  have c0' : (0:ℝ) < s.c0 := by exact_mod_cast c0
  have m0' : (0:ℝ) ≤ s.m := by exact_mod_cast m0
  have ro : 0 < UY / UX := div_pos pUY pUX
  refine ⟨?_, fun len ed => ?_⟩
  · rw [h2]
    refine mul_pos ro ?_
    have g := le_mx (-s.q.lo) s.q.hi
    have g1 : -(s.q.lo : ℝ) ≤ mx (-s.q.lo) s.q.hi := by exact_mod_cast g.1
    have g2 : (s.q.hi : ℝ) ≤ mx (-s.q.lo) s.q.hi := by exact_mod_cast g.2
    have sg' : (mx (-s.q.lo) s.q.hi : ℝ) * s.m < s.r1 * s.c0 * u := by rw [← sc_u]; exact_mod_cast sg
    generalize (mx (-s.q.lo) s.q.hi : ℝ) = Q at *
    have aq : |q * u ^ 2| ≤ Q := abs_le.mpr ⟨by linarith, by linarith⟩
    have b1 : (q * u ^ 2) * (si * u) ≤ Q * s.m := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul (q * u ^ 2), abs_mul si, abs_of_pos u0]
      exact mul_le_mul aq t6 (by positivity) ((abs_nonneg _).trans aq)
    have b2 : (s.r1 : ℝ) * s.c0 ≤ (r * u) * (co * u) := mul_le_mul R1 t1 c0'.le ru.le
    have b3 := mul_le_mul_of_nonneg_right b2 u0.le
    have : 0 < (r * co - q * si) * u ^ 3 := by nlinarith only [b1, b3, sg']
    exact pos_of_mul_pos_left this (by positivity)
  · unfold Step.lenOk at len
    simp only [Bool.and_eq_true, lt_iff, le_iff] at len
    obtain ⟨⟨⟨⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩, p6⟩, p7⟩, p8⟩ := len
    have hl {x : Iv} (h : inside x = true) : x.hi < sc := by unfold inside at h; simp only [Bool.and_eq_true, lt_iff] at h; exact h.2
    obtain ⟨y2, y3, y4⟩ := one_sub_le p1 y0 (hl iy0)
    obtain ⟨z2, z3, z4⟩ := one_sub_le p2 z0 (hl iz0)
    obtain ⟨y5, y6, y7⟩ := one_sub_le p3 y1 (hl iy)
    obtain ⟨z5, z6, z7⟩ := one_sub_le p4 z1 (hl iz)
    have o1 : (0:ℝ) < s.o1 := by exact_mod_cast p5
    have o2 : (0:ℝ) < s.o2 := by exact_mod_cast p6
    have p7' : (s.o1 : ℝ) * s.o1 * (sq s.k.y.lo * sq s.k.z.lo) ≤ u * u * (sq (full s.k.y s.k.dy).hi * sq (full s.k.z s.k.dz).hi) := by rw [← sc_u]; exact_mod_cast p7
    have p8' : u * u * (sq (full s.k.y s.k.dy).lo * sq (full s.k.z s.k.dz).lo : ℝ) ≤ s.o2 * s.o2 * (sq s.k.y.hi * sq s.k.z.hi) := by rw [← sc_u]; exact_mod_cast p8
    have eX : UX ^ 2 * u ^ 4 = (1 - yX ^ 2) * u ^ 2 * ((1 - zX ^ 2) * u ^ 2) := by rw [sX]; ring
    have eY : UY ^ 2 * u ^ 4 = (1 - yY ^ 2) * u ^ 2 * ((1 - zY ^ 2) * u ^ 2) := by rw [sY]; ring
    have P1 := ratio_lo o1 p7' (by rw [eX]; exact mul_le_mul y3 z3 (z4.le.trans z2) ((y4.le.trans y2).trans y3))
      (by rw [eY]; exact mul_le_mul y5 z5 z7.le (y7.le.trans y5)) pUX pUY
    have P2 := ratio_hi o2 p8' (by rw [eX]; exact mul_le_mul y2 z2 z4.le (y4.le.trans y2))
      (by rw [eY]; exact mul_le_mul y6 z6 (z7.le.trans z5) ((y7.le.trans y5).trans y6)) pUX
    exact Step.edge_sound ed x0 y1 z1 ⟨P1, P2⟩ (Step.w_sound ru R2 q1 q2 t1 t2 t3 t4 t5) h1

/-- the sum of the angles of the chain -/
theorem ang_sum {Z : ℕ → V} {v : ℕ} {ks : List Cor} {L : List (ℕ × ℕ)} (h : ks.map tri = L.map fun g => (v, g)) :
    (ks.map (ang Z)).sum = (L.map fun g => angle ⟪Z g.1, Z g.2⟫ ⟪Z v, Z g.1⟫ ⟪Z v, Z g.2⟫).sum := by
  have e : ks.map (ang Z) = (ks.map tri).map fun t : T3 => angle (ip Z t.2.1 t.2.2) (ip Z t.1 t.2.1) (ip Z t.1 t.2.2) := by
    rw [List.map_map]; rfl
  rw [e, h, List.map_map]; rfl

/-- **One step.** `eX`, `eY`: orientations of the two configurations. -/
theorem Step.sound {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} (nX : ∀ i, ‖X i‖ = 1) (nY : ∀ i, ‖Y i‖ = 1) {eX eY : ℝ} (hX : eX = 1 ∨ eX = -1) (hY : eY = 1 ∨ eY = -1)
    {s : Step} (ok : s.ok = true) (x0 : In s.k.x (ip X s.k.b s.k.c)) (y0 : In s.k.y (ip X s.k.a s.k.b)) (z0 : In s.k.z (ip X s.k.a s.k.c))
    (dy : In s.k.dy (del X Y s.k.a s.k.b)) (dz : In s.k.dz (del X Y s.k.a s.k.c)) (vk : ∀ k ∈ s.ks, Val Con X Y k)
    (ch : s.ks.map tri = (arcs s.k.b s.k.c s.l).map fun g => (s.k.a, g))
    (oX : ∀ k ∈ s.ks, 0 < eX * det3 (X k.a) (X k.b) (X k.c)) (oY : ∀ k ∈ s.ks, 0 < eY * det3 (Y k.a) (Y k.b) (Y k.c))
    (pX : 0 < eX * det3 (X s.k.a) (X s.k.b) (X s.k.c)) :
    0 < eY * det3 (Y s.k.a) (Y s.k.b) (Y s.k.c) ∧ (s.ear = true → In s.k.dx (del X Y s.k.b s.k.c)) := by
  have u0 := u_pos
  unfold Step.ok at ok
  simp only [Bool.and_eq_true, all_iff] at ok
  obtain ⟨⟨⟨tk, dok⟩, sok⟩, eok⟩ := ok
  unfold Step.signOk at sok
  simp only [Bool.and_eq_true] at sok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨zy, zz⟩, iy⟩, iz⟩, iy0⟩, iz0⟩, m0⟩, c0⟩, sg⟩ := sok
  rw [lt_iff] at c0 sg
  rw [le_iff] at m0
  have y1 : In (full s.k.y s.k.dy) (ip Y s.k.a s.k.b) := by
    have := full_sound zy y0 dy zero_le_one le_rfl; rwa [show ip X s.k.a s.k.b + 1 * del X Y s.k.a s.k.b = ip Y s.k.a s.k.b by unfold del; ring] at this
  have z1 : In (full s.k.z s.k.dz) (ip Y s.k.a s.k.c) := by
    have := full_sound zz z0 dz zero_le_one le_rfl; rwa [show ip X s.k.a s.k.c + 1 * del X Y s.k.a s.k.c = ip Y s.k.a s.k.c by unfold del; ring] at this
  have a1 := inside_sound iy0 y0
  have a2 := inside_sound iz0 z0
  have a3 := inside_sound iy y1
  have a4 := inside_sound iz z1
  have mem {Z : ℕ → V} {e : ℝ} (o : ∀ k ∈ s.ks, 0 < e * det3 (Z k.a) (Z k.b) (Z k.c)) : ∀ g ∈ arcs s.k.b s.k.c s.l, 0 < e * det3 (Z s.k.a) (Z g.1) (Z g.2) := by
    intro g hg
    have : ((s.k.a, g) : T3) ∈ s.ks.map tri := by rw [ch]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
    obtain ⟨k, hk, e'⟩ := List.mem_map.mp this
    have h := o k hk
    have e1 : k.a = s.k.a := congrArg Prod.fst e'
    have e2 : k.b = g.1 := congrArg (fun t => t.2.1) e'
    have e3 : k.c = g.2 := congrArg (fun t => t.2.2) e'
    rwa [e1, e2, e3] at h
  have cX := closing nX hX s.k.a s.k.b s.k.c s.l a1 a2 (mem oX)
  have cY := closing nY hY s.k.a s.k.b s.k.c s.l a3 a4 (mem oY)
  rw [← ang_sum ch] at cX cY
  have td := down_sound (turns_sound fun k hk => ⟨vk k hk, tk k hk⟩)
  set SX := (s.ks.map (ang X)).sum
  set SY := (s.ks.map (ang Y)).sum
  have pUX : 0 < √((1 - ip X s.k.a s.k.b ^ 2) * (1 - ip X s.k.a s.k.c ^ 2)) := sqrt_pos.mpr (mul_pos a1 a2)
  have pUY : 0 < √((1 - ip Y s.k.a s.k.b ^ 2) * (1 - ip Y s.k.a s.k.c ^ 2)) := sqrt_pos.mpr (mul_pos a3 a4)
  have sX := sq_sqrt (mul_pos a1 a2).le
  have sY := sq_sqrt (mul_pos a3 a4).le
  obtain ⟨w1, w2⟩ := swing pUX.ne' cX.1 cX.2 cY.1 cY.2 rfl rfl
  have detX : (eX * det3 (X s.k.a) (X s.k.b) (X s.k.c)) ^ 2 = D (ip X s.k.b s.k.c) (ip X s.k.a s.k.b) (ip X s.k.a s.k.c) := by
    have e2 : eX ^ 2 = 1 := by rcases hX with h | h <;> rw [h] <;> norm_num
    rw [mul_pow, e2, one_mul, det3_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, nX, nX, nX]
    unfold D ip; ring
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := Step.turn_sound (s := s) (d := SY - SX) td c0
  change ip Y s.k.b s.k.c - ip Y s.k.a s.k.b * ip Y s.k.a s.k.c = _ at w1
  change eY * det3 (Y s.k.a) (Y s.k.b) (Y s.k.c) = _ at w2
  generalize hr : eX * det3 (X s.k.a) (X s.k.b) (X s.k.c) = r at *
  generalize hrY : eY * det3 (Y s.k.a) (Y s.k.b) (Y s.k.c) = rY at *
  change ip Y s.k.b s.k.c - _ = √((1 - ip Y s.k.a s.k.b ^ 2) * (1 - ip Y s.k.a s.k.c ^ 2)) / √((1 - ip X s.k.a s.k.b ^ 2) * (1 - ip X s.k.a s.k.c ^ 2)) *
    ((ip X s.k.b s.k.c - ip X s.k.a s.k.b * ip X s.k.a s.k.c) * _ + r * _) at w1
  change rY = √((1 - ip Y s.k.a s.k.b ^ 2) * (1 - ip Y s.k.a s.k.c ^ 2)) / √((1 - ip X s.k.a s.k.b ^ 2) * (1 - ip X s.k.a s.k.c ^ 2)) *
    (r * _ - (ip X s.k.b s.k.c - ip X s.k.a s.k.b * ip X s.k.a s.k.c) * _) at w2
  -- names for the numbers
  have dd : del X Y s.k.b s.k.c = ip Y s.k.b s.k.c - ip X s.k.b s.k.c := rfl
  rw [dd]
  generalize ip Y s.k.b s.k.c = xY at *
  generalize ip Y s.k.a s.k.b = yY at *
  generalize ip Y s.k.a s.k.c = zY at *
  generalize ip X s.k.b s.k.c = xX at *
  generalize ip X s.k.a s.k.b = yX at *
  generalize ip X s.k.a s.k.c = zX at *
  generalize cos (SY - SX) = co at *
  generalize sin (SY - SX) = si at *
  generalize √((1 - yX ^ 2) * (1 - zX ^ 2)) = UX at *
  generalize √((1 - yY ^ 2) * (1 - zY ^ 2)) = UY at *
  obtain ⟨g1, g2⟩ := Step.arith dok sg m0 c0 iy0 iz0 iy iz x0 y0 z0 y1 z1 pUX pUY sX sY pX detX w1 w2 t1 t2 t3 t4 t5 t6
  refine ⟨g1, fun ear => ?_⟩
  rw [ear] at eok
  simp only [Bool.and_eq_true] at eok
  exact g2 eok.1 eok.2

end K
end Tammes.Loc

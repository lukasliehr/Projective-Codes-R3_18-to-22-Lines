import Lines.Cert18Flip

/-! # A region of the flipped triangulation

`goes_flip`: every configuration in the region `B0` of the triangulation `M0` is congruent to `X`; `M1` arises from `M0` when the diagonal `u v` is replaced by `a b`; then the same holds for a region `B1` of `M1` that passes `flipQ`. -/

noncomputable section
namespace Lines.FlipR
open Tammes Tammes.Loc Tammes.Loc.K Real Lines.LocK
open scoped RealInnerProductSpace
variable {N n : ℕ}

/-- the same triangle, up to rotation -/
def rot3 (f g : Triple N) : Bool := (f.1 == g.1 && f.2.1 == g.2.1 && f.2.2 == g.2.2) || (f.1 == g.2.1 && f.2.1 == g.2.2 && f.2.2 == g.1) || (f.1 == g.2.2 && f.2.1 == g.1 && f.2.2 == g.2.1)

theorem rot3_det {f g : Triple N} (k : rot3 f g = true) (Y : Fin N → V) : det3 (Y f.1) (Y f.2.1) (Y f.2.2) = det3 (Y g.1) (Y g.2.1) (Y g.2.2) := by
  simp only [rot3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  rcases k with (⟨⟨a, b⟩, d⟩ | ⟨⟨a, b⟩, d⟩) | ⟨⟨a, b⟩, d⟩ <;> rw [a, b, d]
  · rw [det3_rot]
  · rw [← det3_rot]

/-- the product of `i j` lies between `m - r` and `m + r` in the region `B`; `cu` is an upper bound of the coherence -/
def bndQ (h : N = n + n) (B : List (Rg N)) (q : ℕ) (cu : ℚ) (i j : Fin N) (m r : ℚ) : Bool :=
  B.any fun x => samePair h i j x.a x.b && decide (m - r ≤ -(x.lo : ℚ) / q) && ((x.up && decide ((x.hi : ℚ) / q ≤ m + r)) || (!(i == j) && decide (cu ≤ m + r)))

theorem bndQ_sound {h : N = n + n} {c : ℝ} {cu : ℚ} (c1 : -1 ≤ c) (cc : c ≤ cu) {Z : Fin n → V} (hZ : SepL c Z) {B : List (Rg N)} {q : ℕ} {M : List (Triple N)} (k : NearR B q M (prodI fun _ _ => 0) (lift h Z)) {i j : Fin N} {m r : ℚ}
    (ok : bndQ h B q cu i j m r = true) : |⟪lift h Z i, lift h Z j⟫ - m| ≤ r := by
  obtain ⟨x, hx, t⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at t
  obtain ⟨⟨e, l⟩, u⟩ := t
  obtain ⟨w1, w2⟩ := k.1 x hx
  simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2
  have e' := samePair_eq e Z
  have l' : (m : ℝ) - r ≤ -(x.lo : ℝ) / q := by exact_mod_cast l
  have up : ⟪lift h Z i, lift h Z j⟫ ≤ (m : ℝ) + r := by
    rcases u with ⟨a, b⟩ | ⟨a, b⟩
    · have b' := (Rat.cast_le (K := ℝ)).mpr b
      push_cast at b'
      rw [e']; exact (w2 a).trans b'
    · exact (((hZ.lift h c1).2 i j a).trans cc).trans (by exact_mod_cast b)
  rw [abs_le]
  constructor
  · rw [e']; rw [neg_div] at l'; linarith
  · linarith

/-- the test of a flip -/
def flipQ (h : N = n + n) (a b u v : Fin N) (M0 M1 : List (Triple N)) (B0 B1 : List (Rg N)) (q : ℕ) (cu : ℚ) (m r : Q5) (q0 q1 : ℚ) : Bool :=
  (M0.all fun f => (M1.any fun g => rot3 f g) || rot3 f (a, v, u) || rot3 f (v, b, u) || rot3 f (tau h v, tau h a, tau h u) || rot3 f (tau h b, tau h v, tau h u)) &&
  (B0.all fun r0 => (B1.any fun r1 => samePair h r0.a r0.b r1.a r1.b && decide (r1.lo ≤ r0.lo) && (!r0.up || (r1.up && decide (r1.hi ≤ r0.hi)))) ||
    (samePair h r0.a r0.b u v && decide (-(r0.lo : ℚ) / q ≤ q0) && (!r0.up || decide (q1 ≤ (r0.hi : ℚ) / q)))) &&
  (M1.any fun g => rot3 (a, b, u) g) && (M1.any fun g => rot3 (b, a, v) g) &&
  bndQ h B1 q cu a b m.a r.a && bndQ h B1 q cu a u m.b r.b && bndQ h B1 q cu b u m.c r.c && bndQ h B1 q cu a v m.d r.d && bndQ h B1 q cu b v m.e r.e

theorem goes_flip {h : N = n + n} {c : ℝ} {cu : ℚ} (c1 : -1 ≤ c) (cc : c ≤ cu) {X : Fin n → V} {q : ℕ} (q0' : 0 < q) (a b u v : Fin N) {M0 M1 : List (Triple N)} {B0 B1 : List (Rg N)} (m r : Q5) (q0 q1 lam mu t : ℚ)
    (num : numOk r m q0 q1 lam mu t = true) (ok : flipQ h a b u v M0 M1 B0 B1 q cu m r q0 q1 = true) (g : Goes h c X q M0 B0) : Goes h c X q M1 B1 := fun Z hZ k => by
  simp only [flipQ, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ := ok
  have B := fun {i j : Fin N} {m r : ℚ} (o : bndQ h B1 q cu i j m r = true) => bndQ_sound c1 cc hZ k o
  obtain ⟨s, hs, o⟩ := k.2
  have sp := lift_sphere h hZ.1
  have fm {f : Triple N} (e : (M1.any fun g => rot3 f g) = true) : 0 < s * det3 (lift h Z f.1) (lift h Z f.2.1) (lift h Z f.2.2) := by
    obtain ⟨g, hg, e⟩ := List.any_eq_true.mp e
    rw [rot3_det e]; exact o g hg
  obtain ⟨⟨p0, p1⟩, d1, d2⟩ := flip_vec num (sp a) (sp b) (sp u) (sp v) hs (fm k3) (fm k4) (B k5) (B k6) (B k7) (B k8) (B k9)
  have an (x y z : V) : det3 (-x) (-y) (-z) = det3 y x z := by unfold det3; simp only [PiLp.neg_apply]; ring
  refine g Z hZ ⟨fun r0 hr => ?_, s, hs, fun f hf => ?_⟩
  · simp only [prodI, Int.cast_zero, zero_div, sub_zero]
    have := k2 r0 hr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    have q0r : (0:ℝ) < q := by exact_mod_cast q0'
    rcases this with ⟨r1, hr1, ⟨e, l⟩, w⟩ | ⟨⟨e, l⟩, w⟩
    · obtain ⟨w1, w2⟩ := k.1 r1 hr1
      simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2
      rw [samePair_eq e Z]
      have l' : (r1.lo : ℝ) ≤ r0.lo := by exact_mod_cast l
      refine ⟨le_trans (neg_le_neg (div_le_div_of_nonneg_right l' q0r.le)) w1, fun up => ?_⟩
      obtain ⟨u1, u2⟩ := w.resolve_left (by rw [up]; decide)
      have u' : (r1.hi : ℝ) ≤ r0.hi := by exact_mod_cast u2
      exact (w2 u1).trans (div_le_div_of_nonneg_right u' q0r.le)
    · rw [samePair_eq e Z]
      have l' : -(r0.lo : ℝ) / q ≤ q0 := by exact_mod_cast l
      refine ⟨by rw [← neg_div]; exact l'.trans p0, fun up => ?_⟩
      have u' := w.resolve_left (by rw [up]; decide)
      have u' := (Rat.cast_le (K := ℝ)).mpr u'
      push_cast at u'
      exact p1.trans u'
  · have := k1 f hf
    simp only [Bool.or_eq_true] at this
    rcases this with (((e | e) | e) | e) | e
    · exact fm e
    · rw [rot3_det e]; exact d1
    · rw [rot3_det e]; exact d2
    · rw [rot3_det e]; simp only [lift_tau, an]; exact d1
    · rw [rot3_det e]; simp only [lift_tau, an]; exact d2
end Lines.FlipR
#print axioms Lines.FlipR.goes_flip

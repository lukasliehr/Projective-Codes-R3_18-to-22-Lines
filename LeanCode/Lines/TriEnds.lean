import Lines.TriRow

/-! # The triangle row with both ends of a product

A row whose linear parts cancel at every edge. For one triangle the corners with `x e = lo e` and with `x e = hi e` get their own bounds `m0`, `m1`; all other terms together are `R`.
`row_ends`: `(hi e - x e) (m0 + R) + (x e - lo e) (m1 + R) <= 0`. So `m0 + R > 0` gives a new lower end (`ends_lo`), `m1 + R > 0` a new upper end (`ends_hi`), both a contradiction (`ends_dead`). -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set

/-- one variable with its own end values, the two others at their corners -/
theorem box_ends {g : ℝ → ℝ → ℝ → ℝ} {f' f'' : ℝ → ℝ → ℝ → ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ h₁ M₁ K₂ K₃ m0 m1 : ℝ}
    (d1 : ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, ∀ t ∈ Icc a₁ b₁, HasDerivAt (fun x => g x y z) (f' y z t) t)
    (d2 : ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, ∀ t ∈ Icc a₁ b₁, HasDerivAt (f' y z) (f'' y z t) t)
    (hM : ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃, ∀ t ∈ Icc a₁ b₁, f'' y z t ≤ M₁) (M0 : 0 ≤ M₁) (hh : b₁ - a₁ ≤ 2 * h₁)
    (h2 : ∀ x, x = a₁ ∨ x = b₁ → ∀ z ∈ Icc a₃ b₃, Dips (fun y => g x y z) a₂ b₂ K₂)
    (h3 : ∀ x, x = a₁ ∨ x = b₁ → ∀ y, y = a₂ ∨ y = b₂ → Dips (fun z => g x y z) a₃ b₃ K₃)
    (c0 : ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → m0 ≤ g a₁ y z) (c1 : ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → m1 ≤ g b₁ y z)
    {x y z : ℝ} (hx : x ∈ Icc a₁ b₁) (hy : y ∈ Icc a₂ b₂) (hz : z ∈ Icc a₃ b₃) :
    (b₁ - x) * m0 + (x - a₁) * m1 ≤ (b₁ - a₁) * (g x y z + (h₁ ^ 2 * M₁ / 2 + K₂ + K₃)) := by
  have s (x : ℝ) (ex : x = a₁ ∨ x = b₁) (m : ℝ) (c : ∀ y, y = a₂ ∨ y = b₂ → ∀ z, z = a₃ ∨ z = b₃ → m ≤ g x y z) : m - K₃ - K₂ ≤ g x y z :=
    h2 x ex z hz y hy _ (h3 x ex _ (.inl rfl) z hz m (c _ (.inl rfl) _ (.inl rfl)) (c _ (.inl rfl) _ (.inr rfl)))
      (h3 x ex _ (.inr rfl) z hz m (c _ (.inr rfl) _ (.inl rfl)) (c _ (.inr rfl) _ (.inr rfl)))
  have e0 := s a₁ (.inl rfl) m0 c0
  have e1 := s b₁ (.inr rfl) m1 c1
  have ch := chord_le (d1 y hy z hz) (d2 y hy z hz) (hM y hy z hz) hx
  have p0 : 0 ≤ b₁ - x := by linarith [hx.2]
  have p1 : 0 ≤ x - a₁ := by linarith [hx.1]
  have k : (x - a₁) * (b₁ - x) ≤ h₁ ^ 2 := by nlinarith [sq_nonneg ((x - a₁) - (b₁ - x))]
  have k' : (x - a₁) * (b₁ - x) * M₁ / 2 ≤ h₁ ^ 2 * M₁ / 2 := by linarith [mul_le_mul_of_nonneg_right k M0]
  have p2 : 0 ≤ b₁ - a₁ := by linarith
  linarith [mul_le_mul_of_nonneg_left e0 p0, mul_le_mul_of_nonneg_left e1 p1, mul_le_mul_of_nonneg_left k' p2]

/-- the triangle with its next corner first -/
def Fc.rot (f : Fc) : Fc := ⟨f.b, f.c, f.a, f.e2, f.e3, f.e1⟩
def Cf.rot (t : Cf) : Cf := ⟨t.k2, t.k3, t.k1, t.M2, t.M3, t.M1, t.m⟩

theorem gF_rot (w : ℕ → ℝ) (f : Fc) (t : Cf) (p q r : ℝ) : gF w f.rot t.rot q r p = gF w f t p q r := by
  unfold gF Fc.rot Cf.rot; simp only; rw [gT_rot (w f.a)]; ring
theorem corrB_rot (h : ℕ → ℝ) (f : Fc) (t : Cf) : corrB h f.rot t.rot = corrB h f t := by unfold corrB Fc.rot Cf.rot; ring

theorem FaceOk.rot {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} (o : FaceOk w lo hi h f t) : FaceOk w lo hi h f.rot t.rot :=
  ⟨fun q hq r hr p hp => (o.good p hp q hq r hr).rot.rot, fun q hq r hr p hp => o.d2 p hp q hq r hr, fun q hq r hr p hp => o.d3 p hp q hq r hr, fun q hq r hr p hp => o.d1 p hp q hq r hr,
    o.M2, o.M3, o.M1, o.h2, o.h3, o.h1, fun q hq r hr p hp => by rw [gF_rot]; exact o.corner p hp q hq r hr⟩

/-- a triangle with own bounds `m0`, `m1` at the two ends of the product of `e` -/
def EndOk (w lo hi h : ℕ → ℝ) (f : Fc) (t : Cf) (e : ℕ) (m0 m1 : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, x f.e1 ∈ Icc (lo f.e1) (hi f.e1) → x f.e2 ∈ Icc (lo f.e2) (hi f.e2) → x f.e3 ∈ Icc (lo f.e3) (hi f.e3) →
    (hi e - x e) * m0 + (x e - lo e) * m1 ≤ (hi e - lo e) * (gF w f t (x f.e1) (x f.e2) (x f.e3) + corrB h f t)

/-- the product of the first side -/
theorem FaceOk.end1 {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} (o : FaceOk w lo hi h f t) {m0 m1 : ℝ}
    (c0 : ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 → m0 ≤ gF w f t (lo f.e1) q r)
    (c1 : ∀ q, q = lo f.e2 ∨ q = hi f.e2 → ∀ r, r = lo f.e3 ∨ r = hi f.e3 → m1 ≤ gF w f t (hi f.e1) q r) : EndOk w lo hi h f t f.e1 m0 m1 := fun x hx hy hz => by
  have e1 := hx.1.trans hx.2
  have e2 := hy.1.trans hy.2
  have en1 : ∀ x, x = lo f.e1 ∨ x = hi f.e1 → x ∈ Icc (lo f.e1) (hi f.e1) := fun x h => by rcases h with rfl | rfl <;> simp [e1]
  have en2 : ∀ x, x = lo f.e2 ∨ x = hi f.e2 → x ∈ Icc (lo f.e2) (hi f.e2) := fun x h => by rcases h with rfl | rfl <;> simp [e2]
  have := box_ends (g := gF w f t) (f' := fun q r p => F (w f.a) (w f.b) (w f.c) p r q + t.k1) (f'' := fun q r p => T2 (w f.a) (w f.b) (w f.c) p r q)
    (h₁ := h f.e1) (M₁ := t.M1) (K₂ := h f.e2 ^ 2 * t.M2 / 2) (K₃ := h f.e3 ^ 2 * t.M3 / 2) (m0 := m0) (m1 := m1)
    (fun q hq r hr p hp => by
      have := (gT_deriv (w f.a) (w f.b) (w f.c) (o.good p hp q hq r hr)).fun_add (((hasDerivAt_id' p).const_mul t.k1).add_const (t.k2 * q + t.k3 * r))
      refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      unfold gF; ring)
    (fun q hq r hr p hp => (gT_deriv2 (w f.a) (w f.b) (w f.c) (o.good p hp q hq r hr)).add_const t.k1)
    (fun q hq r hr p hp => o.d1 p hp q hq r hr) o.M1 o.h1
    (fun p ep r hr => by
      have hp := en1 p ep
      have := dips_p (wa := w f.b) (wb := w f.c) (wc := w f.a) (l := t.k2) (k := t.k1 * p + t.k3 * r) (q := r) (r := p)
        (fun q hq => (o.good p hp q hq r hr).rot.rot) (fun q hq => o.d2 p hp q hq r hr) o.M2 o.h2
      refine cast (congrArg (fun f => Dips f _ _ _) (funext fun q => ?_)) this
      unfold gF; rw [gT_rot (w f.a)]; ring)
    (fun p ep q eq => by
      have hp := en1 p ep
      have hq := en2 q eq
      have := dips_p (wa := w f.c) (wb := w f.a) (wc := w f.b) (l := t.k3) (k := t.k1 * p + t.k2 * q) (q := p) (r := q)
        (fun r hr => (o.good p hp q hq r hr).rot) (fun r hr => o.d3 p hp q hq r hr) o.M3 o.h3
      refine cast (congrArg (fun f => Dips f _ _ _) (funext fun r => ?_)) this
      unfold gF; rw [gT_rot (w f.a), gT_rot (w f.b)]; ring) c0 c1 hx hy hz
  refine this.trans (le_of_eq ?_)
  unfold corrB; ring

theorem EndOk.of_rot {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} {e : ℕ} {m0 m1 : ℝ} (k : EndOk w lo hi h f.rot t.rot e m0 m1) : EndOk w lo hi h f t e m0 m1 := fun x h1 h2 h3 => by
  have := k x h2 h3 h1
  rw [corrB_rot] at this
  exact this.trans (le_of_eq (by rw [show gF w f.rot t.rot (x f.rot.e1) (x f.rot.e2) (x f.rot.e3) = gF w f t (x f.e1) (x f.e2) (x f.e3) from gF_rot ..]))

/-- the product of the second side -/
theorem FaceOk.end2 {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} (o : FaceOk w lo hi h f t) {m0 m1 : ℝ}
    (c0 : ∀ r, r = lo f.e3 ∨ r = hi f.e3 → ∀ p, p = lo f.e1 ∨ p = hi f.e1 → m0 ≤ gF w f t p (lo f.e2) r)
    (c1 : ∀ r, r = lo f.e3 ∨ r = hi f.e3 → ∀ p, p = lo f.e1 ∨ p = hi f.e1 → m1 ≤ gF w f t p (hi f.e2) r) : EndOk w lo hi h f t f.e2 m0 m1 :=
  .of_rot (o.rot.end1 (fun r hr p hp => by rw [gF_rot]; exact c0 r hr p hp) fun r hr p hp => by rw [gF_rot]; exact c1 r hr p hp)

/-- the product of the third side -/
theorem FaceOk.end3 {w lo hi h : ℕ → ℝ} {f : Fc} {t : Cf} (o : FaceOk w lo hi h f t) {m0 m1 : ℝ}
    (c0 : ∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → m0 ≤ gF w f t p q (lo f.e3))
    (c1 : ∀ p, p = lo f.e1 ∨ p = hi f.e1 → ∀ q, q = lo f.e2 ∨ q = hi f.e2 → m1 ≤ gF w f t p q (hi f.e3)) : EndOk w lo hi h f t f.e3 m0 m1 :=
  .of_rot (o.rot.end2 (fun p hp q hq => by rw [gF_rot]; exact c0 p hp q hq) fun p hp q hq => by rw [gF_rot]; exact c1 p hp q hq)

/-- **The row with both ends.** `s` is the triangle with the own bounds, `R'` are the others; `A`: the angle sum; the linear parts cancel. -/
theorem row_ends {w lo hi h x : ℕ → ℝ} {R R' : List (Fc × Cf)} {s : Fc × Cf} (perm : R.Perm (s :: R')) (ok : ∀ s ∈ R', FaceOk w lo hi h s.1 s.2) {e : ℕ} {m0 m1 : ℝ}
    (special : EndOk w lo hi h s.1 s.2 e m0 m1) (he : x e ∈ Icc (lo e) (hi e))
    (box : ∀ s ∈ R, x s.1.e1 ∈ Icc (lo s.1.e1) (hi s.1.e1) ∧ x s.1.e2 ∈ Icc (lo s.1.e2) (hi s.1.e2) ∧ x s.1.e3 ∈ Icc (lo s.1.e3) (hi s.1.e3))
    {A u v : ℝ} (ang : (R.map fun s => gT (w s.1.a) (w s.1.b) (w s.1.c) (x s.1.e1) (x s.1.e2) (x s.1.e3)).sum = A)
    (lin : (R.map fun s => s.2.k1 * x s.1.e1 + s.2.k2 * x s.1.e2 + s.2.k3 * x s.1.e3).sum = 0)
    (hu : u ≤ m0 + ((R'.map fun s => s.2.m - corrB h s.1 s.2).sum - corrB h s.1 s.2 - A)) (hv : v ≤ m1 + ((R'.map fun s => s.2.m - corrB h s.1 s.2).sum - corrB h s.1 s.2 - A)) :
    (hi e - x e) * u + (x e - lo e) * v ≤ 0 := by
  have b0 := box s (perm.symm.subset List.mem_cons_self)
  have sp := special x b0.1 b0.2.1 b0.2.2
  have rest := row_le ok (fun s hs => box s (perm.symm.subset (List.mem_cons_of_mem _ hs))) rfl rfl
  rw [(perm.map _).sum_eq, List.map_cons, List.sum_cons] at ang lin
  have tot : gF w s.1 s.2 (x s.1.e1) (x s.1.e2) (x s.1.e3) + (R'.map fun s => s.2.m - corrB h s.1 s.2).sum ≤ A := by unfold gF; linarith
  have p0 : 0 ≤ hi e - x e := by linarith [he.2]
  have p1 : 0 ≤ x e - lo e := by linarith [he.1]
  have p2 : 0 ≤ hi e - lo e := by linarith
  linarith [mul_le_mul_of_nonneg_left hu p0, mul_le_mul_of_nonneg_left hv p1, mul_le_mul_of_nonneg_left tot p2]

section
variable {l h x u v n : ℝ} (k : (h - x) * u + (x - l) * v ≤ 0) (hx : l ≤ x ∧ x ≤ h)
include k hx

/-- both ends are impossible -/
theorem ends_dead (lt : l < h) (hu : 0 < u) (hv : 0 < v) : False := by
  have a := mul_nonneg (sub_nonneg.mpr hx.2) hu.le
  have b := mul_nonneg (sub_nonneg.mpr hx.1) hv.le
  rcases lt_or_ge x h with p | p
  · linarith [mul_pos (sub_pos.mpr p) hu]
  · linarith [mul_pos (sub_pos.mpr (lt.trans_le p)) hv]

omit hx in
/-- a new lower end -/
theorem ends_lo (hu : v < u) (hn : n * (u - v) ≤ h * u - l * v) : n ≤ x :=
  le_of_mul_le_mul_right (by linarith : n * (u - v) ≤ x * (u - v)) (sub_pos.mpr hu)

omit hx in
/-- a new upper end -/
theorem ends_hi (hv : u < v) (hn : l * v - h * u ≤ n * (v - u)) : x ≤ n :=
  le_of_mul_le_mul_right (by linarith : x * (v - u) ≤ n * (v - u)) (sub_pos.mpr hv)
end

end Lines.TriS
#print axioms Lines.TriS.row_ends
#print axioms Lines.TriS.FaceOk.end3
#print axioms Lines.TriS.ends_dead

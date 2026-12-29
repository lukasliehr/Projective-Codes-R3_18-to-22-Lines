import Lines.Cert18Low

/-! # End boxes in which a product can fall below `1/2`: a larger set of rows

As Lines/Cert18Low.lean: the product `s` of an edge is replaced by `max s (1/2)`. There the weights had to be `≥ 0` opposite to the edge and `≤ 0` at its ends. Here only the derivative of the weighted sum of the angles in `s` has to be `≤ 0`:
`(wb (r - s q) + wc (q - s r)) / (1 - s ^ 2) ≤ wa` (`gT_raise2`), for which `wb u + wc v ≤ 3/4 wa` at the four corners of a rectangle for `(u, v)` is enough (`Kon`, `conQ`). -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd wo)

theorem conc {al be a b x : ℝ} (fa : 0 < al + be * a - a ^ 2) (fb : 0 < al + be * b - b ^ 2) (h1 : a ≤ x) (h2 : x ≤ b) : 0 < al + be * x - x ^ 2 := by
  rcases eq_or_lt_of_le h2 with e | e
  · rw [e]; exact fb
  have p1 : 0 < (b - x) * (al + be * a - a ^ 2) := mul_pos (by linarith) fa
  have p2 : 0 ≤ (x - a) * (al + be * b - b ^ 2) := mul_nonneg (by linarith) fb.le
  have p3 : 0 ≤ (b - a) * ((x - a) * (b - x)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have k : 0 < (b - a) * (al + be * x - x ^ 2) := by nlinarith
  exact pos_of_mul_pos_right k (by linarith)

/-- the Gram determinant is positive in a box, if it is positive at the eight corners -/
theorem D_box {a0 a1 b0 b1 c0 c1 a b c : ℝ} (h : ∀ x ∈ [a0, a1], ∀ y ∈ [b0, b1], ∀ z ∈ [c0, c1], 0 < D x y z) (ha : a0 ≤ a ∧ a ≤ a1) (hb : b0 ≤ b ∧ b ≤ b1) (hc : c0 ≤ c ∧ c ≤ c1) : 0 < D a b c := by
  have s1 : ∀ y ∈ [b0, b1], ∀ z ∈ [c0, c1], 0 < D a y z := fun y hy z hz => by
    have k0 := h a0 (by simp) y hy z hz
    have k1 := h a1 (by simp) y hy z hz
    unfold D at *
    have := conc (al := 1 - y ^ 2 - z ^ 2) (be := 2 * y * z) (a := a0) (b := a1) (x := a) (by linarith) (by linarith) ha.1 ha.2
    linarith
  have s2 : ∀ z ∈ [c0, c1], 0 < D a b z := fun z hz => by
    have k0 := s1 b0 (by simp) z hz
    have k1 := s1 b1 (by simp) z hz
    unfold D at *
    have := conc (al := 1 - a ^ 2 - z ^ 2) (be := 2 * a * z) (a := b0) (b := b1) (x := b) (by linarith) (by linarith) hb.1 hb.2
    linarith
  have k0 := s2 c0 (by simp)
  have k1 := s2 c1 (by simp)
  unfold D at *
  have := conc (al := 1 - a ^ 2 - b ^ 2) (be := 2 * a * b) (a := c0) (b := c1) (x := c) (by linarith) (by linarith) hc.1 hc.2
  linarith

/-- the weighted sum of the angles does not grow when the first product rises to `1/2` -/
theorem gT_raise2 {wa wb wc s q r : ℝ} (s0 : 0 ≤ s) (h : s ≤ 1 / 2) (q0 : 0 ≤ q) (q1 : q < 1) (r0 : 0 ≤ r) (r1 : r < 1) (dp : ∀ t ∈ Icc s (1 / 2), 0 < D t r q) (ha : 0 ≤ wa)
    (k : ∀ t ∈ Icc s (1 / 2), wb * (r - t * q) + wc * (q - t * r) ≤ 3 / 4 * wa) : gT wa wb wc (1 / 2) q r ≤ gT wa wb wc s q r := by
  have good : ∀ t ∈ Icc s (1 / 2), Good t r q := fun t ht => ⟨dp t ht, by nlinarith [ht.1, ht.2], by nlinarith, by nlinarith⟩
  have an : AntitoneOn (fun t => gT wa wb wc t q r) (Icc s (1 / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => (gT_deriv wa wb wc (good t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (gT_deriv wa wb wc (good t (interior_subset ht))).differentiableAt.differentiableWithinAt) fun t ht => by
        have ht := interior_subset ht
        have g := good t ht
        rw [(gT_deriv wa wb wc g).deriv]
        have e : F wa wb wc t r q = ((wb * (r - t * q) + wc * (q - t * r)) / (1 - t ^ 2) - wa) * S t r q := by unfold F P Q; ring
        rw [e]
        refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((div_le_iff₀ g.x).mpr ((k t ht).trans ?_))) (S_pos g.d).le
        nlinarith [ht.1, ht.2, mul_nonneg ha (show (0:ℝ) ≤ 1 / 4 - t ^ 2 by nlinarith [ht.1, ht.2])]
  exact an (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

/-- the condition for the weights at the triangle `a b c` with the raised edge `b c`; units: `(u - 2048) / 1024` -/
structure Kon where
  a : ℕ
  b : ℕ
  c : ℕ
  u0 : ℕ
  u1 : ℕ
  v0 : ℕ
  v1 : ℕ
def Kon.Ok (k : Kon) (w : ℕ → ℝ) : Prop := 0 ≤ w k.a ∧ ∀ u v : ℝ, (k.u0 : ℝ) - 2048 ≤ 1024 * u → 1024 * u ≤ (k.u1 : ℝ) - 2048 → (k.v0 : ℝ) - 2048 ≤ 1024 * v → 1024 * v ≤ (k.v1 : ℝ) - 2048 → w k.b * u + w k.c * v ≤ 3 / 4 * w k.a

/-- the products `t ≤ 1/2`, `y`, `z` of the three sides: positive Gram determinant at the corners -/
def dQ (t y z : ℕ) : Bool := Nat.blt (Nat.mul 1073741824 (Nat.add (Nat.mul t t) (Nat.add (Nat.mul y y) (Nat.mul z z)))) (Nat.add 1237940039285380274899124224 (Nat.mul 2 (Nat.mul t (Nat.mul y z))))
def dBox (t : ℕ) (y z : Iv) : Bool := (dQ t y.lo z.lo && dQ t y.lo z.hi) && (dQ t y.hi z.lo && dQ t y.hi z.hi)
def konB (s y z : Iv) (k : Kon) : Bool :=
  (Nat.ble (k.u0 * 2097152 + y.hi) (2 * z.lo + 4294967296) && Nat.ble (z.hi * 1073741824 + 2305843009213693952) (k.u1 * 1125899906842624 + s.lo * y.lo)) &&
  (Nat.ble (k.v0 * 2097152 + z.hi) (2 * y.lo + 4294967296) && Nat.ble (y.hi * 1073741824 + 2305843009213693952) (k.v1 * 1125899906842624 + s.lo * z.lo))
def triK (K : List Kon) (st : List Iv) (e a b c x y z : ℕ) : Bool := !(Nat.beq x e) || (!(Nat.beq y e) && !(Nat.beq z e) && Nat.blt y st.length && Nat.blt z st.length && Nat.blt (st.getD y ⟨0, 0⟩).hi 1073741824 && Nat.blt (st.getD z ⟨0, 0⟩).hi 1073741824 &&
  dBox (st.getD x ⟨0, 0⟩).lo (st.getD y ⟨0, 0⟩) (st.getD z ⟨0, 0⟩) && dBox 536870912 (st.getD y ⟨0, 0⟩) (st.getD z ⟨0, 0⟩) &&
  K.any fun k => Nat.beq k.a a && Nat.beq k.b b && Nat.beq k.c c && konB (st.getD x ⟨0, 0⟩) (st.getD y ⟨0, 0⟩) (st.getD z ⟨0, 0⟩) k)
def raisK (G : Geo) (K : List Kon) (st : List Iv) (e : ℕ) : Bool := Nat.blt e st.length && G.T.all fun t => triK K st e t.a t.b t.c t.x t.y t.z && triK K st e t.b t.c t.a t.y t.z t.x && triK K st e t.c t.a t.b t.z t.x t.y

theorem dQ_sound {t y z : ℕ} (h : dQ t y z = true) : 0 < D ((t : ℝ) / 1073741824) ((z : ℝ) / 1073741824) ((y : ℝ) / 1073741824) := by
  have h : 1073741824 * (t * t + (y * y + z * z)) < 1237940039285380274899124224 + 2 * (t * (y * z)) := Nat.blt_eq.mp h
  have h : (1073741824 : ℝ) * (t * t + (y * y + z * z)) < 1237940039285380274899124224 + 2 * (t * (y * z)) := by exact_mod_cast h
  have e : D ((t : ℝ) / 1073741824) ((z : ℝ) / 1073741824) ((y : ℝ) / 1073741824) = (1237940039285380274899124224 + 2 * (t * (y * z)) - 1073741824 * (t * t + (y * y + z * z)) : ℝ) / 1237940039285380274899124224 := by unfold D; ring
  rw [e]; exact div_pos (by linarith) (by norm_num)

theorem tri_raise2 {K : List Kon} {st : List Iv} {e a b c x y z : ℕ} (ok : triK K st e a b c x y z = true) {w X : ℕ → ℝ} (s : ∀ k ∈ K, k.Ok w) (inb : InB st X) (he : e < st.length) (ex : x = e) :
    gT (w a) (w b) (w c) (rais e X x) (rais e X y) (rais e X z) ≤ gT (w a) (w b) (w c) (X x) (X y) (X z) := by
  subst ex
  simp only [triK, dBox, konB, Nat.beq_refl, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.ble_eq, List.any_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ny, nz⟩, ly⟩, lz⟩, h1⟩, h2⟩, d0⟩, d1⟩, k, kK, ⟨⟨ka, kb⟩, kc⟩, ⟨c1, c2⟩, c3, c4⟩ := ok
  have ny : y ≠ x := Nat.ne_of_beq_eq_false ny
  have nz : z ≠ x := Nat.ne_of_beq_eq_false nz
  have ry : rais x X y = X y := if_neg ny
  have rz : rais x X z = X z := if_neg nz
  have rx : rais x X x = max (X x) (1 / 2) := if_pos rfl
  rw [ry, rz, rx]
  rcases le_total (1 / 2) (X x) with g | g
  · rw [max_eq_left g]
  rw [max_eq_right g]
  obtain ⟨x0, x1, x2⟩ := inb.at he
  obtain ⟨y0, y1, y2⟩ := inb.at ly
  obtain ⟨z0, z1, z2⟩ := inb.at lz
  have h1 : ((st.getD y ⟨0, 0⟩).hi : ℝ) < 1073741824 := by exact_mod_cast h1
  have h2 : ((st.getD z ⟨0, 0⟩).hi : ℝ) < 1073741824 := by exact_mod_cast h2
  have c1 : (k.u0 * 2097152 + (st.getD y ⟨0, 0⟩).hi : ℝ) ≤ 2 * (st.getD z ⟨0, 0⟩).lo + 4294967296 := by exact_mod_cast c1
  have c2 : ((st.getD z ⟨0, 0⟩).hi * 1073741824 + 2305843009213693952 : ℝ) ≤ k.u1 * 1125899906842624 + (st.getD x ⟨0, 0⟩).lo * (st.getD y ⟨0, 0⟩).lo := by exact_mod_cast c2
  have c3 : (k.v0 * 2097152 + (st.getD z ⟨0, 0⟩).hi : ℝ) ≤ 2 * (st.getD y ⟨0, 0⟩).lo + 4294967296 := by exact_mod_cast c3
  have c4 : ((st.getD y ⟨0, 0⟩).hi * 1073741824 + 2305843009213693952 : ℝ) ≤ k.v1 * 1125899906842624 + (st.getD x ⟨0, 0⟩).lo * (st.getD z ⟨0, 0⟩).lo := by exact_mod_cast c4
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := d0
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := d1
  have p1 := dQ_sound p1; have p2 := dQ_sound p2; have p3 := dQ_sound p3; have p4 := dQ_sound p4
  have q1 := dQ_sound q1; have q2 := dQ_sound q2; have q3 := dQ_sound q3; have q4 := dQ_sound q4
  have l0 : (0:ℝ) ≤ (st.getD x ⟨0, 0⟩).lo := Nat.cast_nonneg _
  have l1 : (0:ℝ) ≤ (st.getD y ⟨0, 0⟩).lo := Nat.cast_nonneg _
  have l2 : (0:ℝ) ≤ (st.getD z ⟨0, 0⟩).lo := Nat.cast_nonneg _
  generalize ((st.getD x ⟨0, 0⟩).lo : ℝ) = xl at *
  generalize ((st.getD x ⟨0, 0⟩).hi : ℝ) = xh at *
  generalize ((st.getD y ⟨0, 0⟩).lo : ℝ) = yl at *
  generalize ((st.getD y ⟨0, 0⟩).hi : ℝ) = yh at *
  generalize ((st.getD z ⟨0, 0⟩).lo : ℝ) = zl at *
  generalize ((st.getD z ⟨0, 0⟩).hi : ℝ) = zh at *
  obtain ⟨wa, ks⟩ := s k kK
  rw [Nat.eq_of_beq_eq_true ka, Nat.eq_of_beq_eq_true kb, Nat.eq_of_beq_eq_true kc] at ks
  rw [Nat.eq_of_beq_eq_true ka] at wa
  refine gT_raise2 x0 g y0 (by linarith) z0 (by linarith) (fun t ht => ?_) wa fun t ht => ks _ _ ?_ ?_ ?_ ?_
  · refine D_box (a0 := xl / 1073741824) (a1 := ((536870912 : ℕ) : ℝ) / 1073741824) (b0 := zl / 1073741824) (b1 := zh / 1073741824) (c0 := yl / 1073741824) (c1 := yh / 1073741824) ?_ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · intro u hu v hv o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv ho
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases ho with rfl | rfl <;> assumption
    · rw [div_le_iff₀ (by norm_num)]; linarith [ht.1]
    · have := ht.2; norm_num; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
    · rw [le_div_iff₀ (by norm_num)]; linarith
  all_goals
    have t1 : xl ≤ t * 1073741824 := by linarith [ht.1]
    have t2 := ht.2
    have t0 : 0 ≤ t := x0.trans ht.1
    have m1 : t * X y ≤ 1 / 2 * X y := mul_le_mul_of_nonneg_right t2 y0
    have m2 : t * X z ≤ 1 / 2 * X z := mul_le_mul_of_nonneg_right t2 z0
    have m3 : xl * yl ≤ (t * 1073741824) * (X y * 1073741824) := mul_le_mul t1 y1 l1 (by positivity)
    have m4 : xl * zl ≤ (t * 1073741824) * (X z * 1073741824) := mul_le_mul t1 z1 l2 (by positivity)
    nlinarith

theorem sum_raise2 {G : Geo} {K : List Kon} {st : List Iv} {e : ℕ} (ok : raisK G K st e = true) {w X : ℕ → ℝ} (s : ∀ k ∈ K, k.Ok w) (inb : InB st X) : sumG G w (rais e X) ≤ sumG G w X := by
  simp only [raisK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at ok
  obtain ⟨he, ok⟩ := ok
  unfold sumG
  refine List.sum_le_sum fun t ht => ?_
  obtain ⟨⟨k1, k2⟩, k3⟩ := ok t ht
  by_cases ex : t.x = e
  · exact tri_raise2 k1 s inb he ex
  by_cases ey : t.y = e
  · rw [gT_rot, gT_rot _ _ _ (X t.x)]; exact tri_raise2 k2 s inb he ey
  by_cases ez : t.z = e
  · rw [gT_rot, gT_rot, gT_rot _ _ _ (X t.x), gT_rot _ _ _ (X t.y)]; exact tri_raise2 k3 s inb he ez
  have r {i : ℕ} (h : i ≠ e) : rais e X i = X i := if_neg h
  rw [r ex, r ey, r ez]

def raisKL (G : Geo) (K : List Kon) : List ℕ → List Iv → Bool
  | [], _ => true
  | e :: L, st => raisK G K st e && raisKL G K L (raisB st e)
theorem raise_all2 {G : Geo} {K : List Kon} : ∀ (L : List ℕ) {st : List Iv} {X : ℕ → ℝ}, raisKL G K L st = true → InB st X →
    ∃ X', InB (raisL st L) X' ∧ (raisL st L).length = st.length ∧ ∀ w, (∀ k ∈ K, k.Ok w) → sumG G w X' ≤ sumG G w X
  | [], _, X, _, b => ⟨X, b, rfl, fun _ _ => le_rfl⟩
  | e :: L, st, X, ok, b => by
    simp only [raisKL, Bool.and_eq_true] at ok
    obtain ⟨X', b', l, s⟩ := raise_all2 L ok.2 (b.raise e)
    exact ⟨X', b', l.trans (by simp [raisB]), fun w hw => (s w hw).trans (sum_raise2 ok.1 hw b)⟩

/-! ## the walk -/
def con1 (A B C u v : ℕ) : Bool := Nat.ble (Nat.add (Nat.add (Nat.mul B u) (Nat.mul C v)) 39845888) (Nat.add (Nat.add (Nat.mul 768 A) (Nat.mul 8192 (Nat.add u v))) (Nat.mul 2048 (Nat.add B C)))
/-- the condition `k` for the row `W` -/
def conQ (W : ℕ) (k : Kon) : Bool := fc (wo 14 k.a W) fun A => fc (wo 14 k.b W) fun B => fc (wo 14 k.c W) fun C =>
  nd (Nat.ble 8192 A) (nd (con1 A B C k.u0 k.v0) (nd (con1 A B C k.u0 k.v1) (nd (con1 A B C k.u1 k.v0) (con1 A B C k.u1 k.v1))))
theorem con1_sound {A B C u v : ℕ} (h : con1 A B C u v = true) : ((B : ℝ) - 8192) * ((u : ℝ) - 2048) + ((C : ℝ) - 8192) * ((v : ℝ) - 2048) ≤ 768 * ((A : ℝ) - 8192) := by
  have h : (B * u + C * v) + 39845888 ≤ (768 * A + 8192 * (u + v)) + 2048 * (B + C) := Nat.ble_eq.mp h
  have h : ((B:ℝ) * u + C * v) + 39845888 ≤ (768 * A + 8192 * (u + v)) + 2048 * (B + C) := by exact_mod_cast h
  linarith
theorem conQ_sound {W : ℕ} {k : Kon} (h : conQ W k = true) : k.Ok (wR W) := by
  simp only [conQ, fcE, ndE, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have h0 : (8192 : ℝ) ≤ (wo 14 k.a W : ℕ) := by exact_mod_cast h0
  have h1 := con1_sound h1; have h2 := con1_sound h2; have h3 := con1_sound h3; have h4 := con1_sound h4
  refine ⟨by unfold wR; linarith, fun u v a1 a2 b1 b2 => ?_⟩
  unfold wR
  generalize ((wo 14 k.a W : ℕ) : ℝ) - 8192 = A at *
  generalize ((wo 14 k.b W : ℕ) : ℝ) - 8192 = B at *
  generalize ((wo 14 k.c W : ℕ) : ℝ) - 8192 = C at *
  rcases le_total 0 B with hB | hB <;> rcases le_total 0 C with hC | hC
  · have := mul_le_mul_of_nonneg_left a2 hB; have := mul_le_mul_of_nonneg_left b2 hC; linarith
  · have := mul_le_mul_of_nonneg_left a2 hB; have := mul_le_mul_of_nonpos_left b1 hC; linarith
  · have := mul_le_mul_of_nonpos_left a1 hB; have := mul_le_mul_of_nonneg_left b2 hC; linarith
  · have := mul_le_mul_of_nonpos_left a1 hB; have := mul_le_mul_of_nonpos_left b1 hC; linarith

/-- a step of `walkCF` whose rows satisfy the conditions `K` -/
def runK (G : Geo) (tab : List Rf) (K : List Kon) (p : Stp) (st : List Iv) (k : List Iv → Bool) : Bool := (p.rows.all fun W => K.all (conQ W)) && Cell.run Flat1.tri2VF G tab p st k
def walkK2 (G : Geo) (tab : List Rf) (K : List Kon) (t : Nd) (st : List Iv) : Bool := walkW (runK G tab K) [] [] t st

variable {N n : ℕ} {h : N = n + n} {c : ℝ} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)} {C : (Fin n → V) → Prop}

/-- **Boxes with products below `1/2`**: the edges `L` are raised; every row satisfies the conditions `K`; the tree excludes the raised box -/
theorem shut_low2 {QQ : (Fin n → V) → Prop} {j0 : ℕ} {tab : List Rf} {t : Nd} {B : List Iv} {K : List Kon} {L : List ℕ} (geo : geoOk G = true) (tb : Cell.tabOk j0 rfOk tab = true) (len : Nat.beq B.length G.E = true)
    (low : raisKL G K L B = true) (ok : walkK2 G tab K t (raisL B L) = true) : Shut h c QQ M G Eh B C := fun Z _ _ _ y b => by
  obtain ⟨X', b', l, s⟩ := raise_all2 L low b
  refine (walkW_sound (m := G.E) (x := X') (C := False) (qs := []) (regs := []) (fun p st k ln ib hk => ?_) rfl (fun _ hq => by cases hq) (fun _ hq => by cases hq) t ok (l.trans (Nat.eq_of_beq_eq_true len)) b').elim
  simp only [runK, Bool.and_eq_true, List.all_eq_true] at hk
  have hk2 : Cell.run tri2 G tab p st k = true := by rw [← Flat1.tri2V_eq, ← Flat1.tri2VF_eq]; exact hk.2
  exact Cell.step_le geo (fun i => ⟨_, Cell.tabOk_sound tb i⟩) (fun W hW => (s _ fun k hk' => conQ_sound (hk.1 W hW k hk')).trans (le_of_eq (y _))) ln ib hk2
end Lines.TriS
#print axioms Lines.TriS.shut_low2

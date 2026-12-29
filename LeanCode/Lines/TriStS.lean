import Lines.TriStM
import Lines.TriGoes
import Lines.TriWalk
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The step is sound

`step_ok`: for products `x` with the angle sums (`SysG`), a true `Stp.run` leads to a box that still contains `x`. The mathematics of one triangle (`TriNum -> FaceNum`) is the hypothesis `Face`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (pk wo nd)

/-- the theorem `TriNum.face` -/
def Face : Prop := ∀ {x0 x1 y0 y1 z0 z1 Wa Wb Wc : ℕ} {C : Bool → Bool → Bool → Corn} {sm tx ty tz Ma Mb Mc : ℕ}, TriNum x0 x1 y0 y1 z0 z1 Wa Wb Wc C sm tx ty tz Ma Mb Mc →
  FaceNum x0 x1 y0 y1 z0 z1 Wa Wb Wc sm tx ty tz Ma Mb Mc

/-! ## the real numbers of a row -/
def loR (st : List Iv) (e : ℕ) : ℝ := (loN st e : ℝ) / 1073741824
def hiR (st : List Iv) (e : ℕ) : ℝ := (hiN st e : ℝ) / 1073741824
def hR (st : List Iv) (e : ℕ) : ℝ := (hiR st e - loR st e) / 2
/-- the weight of a line -/
def wR (W v : ℕ) : ℝ := (wo 14 v W : ℝ) - 8192
/-- the coefficient of an edge -/
def lR (n s2 : ℕ) (st : List Iv) (W e : ℕ) : ℝ := wR W (n + e) * s2 / 4294967296 / (hiR st e - loR st e)
def fcT (t : Tr) : Fc := ⟨t.a, t.b, t.c, t.x, t.y, t.z⟩
/-- the constant terms -/
def kT (n s2 : ℕ) (st : List Iv) (W : ℕ) (t : Tr) : ℝ :=
  sgn t.f * (lR n s2 st W t.x * loR st t.x) + sgn t.g * (lR n s2 st W t.y * loR st t.y) + sgn t.h * (lR n s2 st W t.z * loR st t.z)
def wA (W : ℕ) (t : Tr) : ℝ := |wR W t.a| + |wR W t.b| + |wR W t.c|
/-- the real bound that belongs to the number `v` of a lane -/
def zz (n s2 : ℕ) (st : List Iv) (W : ℕ) (t : Tr) (v : ℕ) : ℝ := ((v : ℝ) - (1152921504606846976 + 24576 * s2)) / 4294967296 - 80 * wA W t / 4294967296 + kT n s2 st W t

theorem lin1_cast {Wa Wb Wc a b c : ℕ} (ha : a ≤ 2 ^ 35) (hb : b ≤ 2 ^ 35) (hc : c ≤ 2 ^ 35) :
    (lin1 Wa Wb Wc a b c : ℝ) = 1152921504606846976 + (a * ((Wa : ℝ) - 8192) + b * ((Wb : ℝ) - 8192) + c * ((Wc : ℝ) - 8192)) := by
  unfold lin1
  have : 8192 * (a + b + c) ≤ 1152921504606846976 := by omega
  rw [Nat.cast_add, Nat.cast_sub this]; push_cast; ring

theorem en_sl {s2 w : ℕ} (hw : w < 16384) (f i : Bool) : ((en i (s2 * 8192) (sl f (s2 * 8192) (s2 * w)) : ℕ) : ℝ) = 8192 * s2 + if i = true then sgn f * (((w : ℝ) - 8192) * s2) else 0 := by
  have le : s2 * w ≤ 2 * (s2 * 8192) := by have := Nat.mul_le_mul_left s2 hw.le; omega
  cases i
  · simp only [en, cond, Bool.false_eq_true, if_false, add_zero]; push_cast; ring
  · cases f
    · simp only [en, cond, sl, sgn, Bool.false_eq_true, if_false, if_true]; rw [Nat.cast_sub le]; push_cast; ring
    · simp only [en, cond, sl, sgn, if_true]; push_cast; ring

theorem side_term {n s2 : ℕ} {st : List Iv} {W e : ℕ} (f i : Bool) (hi : i = true → loN st e < hiN st e) :
    sgn f * lR n s2 st W e * ((en i (loN st e) (hiN st e) : ℕ) / 1073741824 : ℝ) = sgn f * (lR n s2 st W e * loR st e) + (if i = true then sgn f * (wR W (n + e) * s2) else 0) / 4294967296 := by
  cases i
  · simp only [en, cond, Bool.false_eq_true, if_false, loR]; ring
  · have h : (loN st e : ℝ) < hiN st e := by exact_mod_cast hi rfl
    have d : hiR st e - loR st e ≠ 0 := by unfold hiR loR; rw [← sub_div]; exact (div_pos (sub_pos.mpr h) (by norm_num)).ne'
    have k : lR n s2 st W e * (hiR st e - loR st e) = wR W (n + e) * s2 / 4294967296 := by unfold lR; field_simp
    simp only [en, cond, if_true]
    have e1 : ((hiN st e : ℕ) / 1073741824 : ℝ) = loR st e + (hiR st e - loR st e) := by unfold hiR; ring
    rw [e1, mul_add, mul_assoc _ _ (hiR st e - loR st e), k]; ring

theorem ang_term {a : ℕ} {t w : ℝ} (h : |(a : ℝ) - t * 4294967296| ≤ 80) : a * w ≤ w * t * 4294967296 + 80 * |w| := by
  have : ((a : ℝ) - t * 4294967296) * w ≤ 80 * |w| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _))
  linarith

section face
variable {n s2 : ℕ} {st : List Iv} {D : TD} {W : ℕ}

/-- **a corner of the box**: the number of the lane is below the function of the triangle -/
theorem val_le (ok : TriOk n s2 st D W) {t' : Cf} (k1 : t'.k1 = sgn D.t.f * lR n s2 st W D.t.x) (k2 : t'.k2 = sgn D.t.g * lR n s2 st W D.t.y) (k3 : t'.k3 = sgn D.t.h * lR n s2 st W D.t.z) (i j k : Bool)
    (hi : i = true → loN st D.t.x < hiN st D.t.x) (hj : j = true → loN st D.t.y < hiN st D.t.y) (hk : k = true → loN st D.t.z < hiN st D.t.z) {m : ℕ}
    (hm : m ≤ vl D.C (s2 * 8192) (wo 14 D.t.a W) (wo 14 D.t.b W) (wo 14 D.t.c W) (sl D.t.f (s2 * 8192) (s2 * wo 14 (n + D.t.x) W)) (sl D.t.g (s2 * 8192) (s2 * wo 14 (n + D.t.y) W))
      (sl D.t.h (s2 * 8192) (s2 * wo 14 (n + D.t.z) W)) i j k) :
    zz n s2 st W D.t m ≤ gF (wR W) (fcT D.t) t' (en i (loN st D.t.x) (hiN st D.t.x) / 1073741824) (en j (loN st D.t.y) (hiN st D.t.y) / 1073741824) (en k (loN st D.t.z) (hiN st D.t.z) / 1073741824) := by
  have c := ok.num.corn i j k
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := c.le (half_of (en_ok ok.num.ix i)) (half_of (en_ok ok.num.iy j)) (half_of (en_ok ok.num.iz k))
  have q1 := side_term (n := n) (s2 := s2) (W := W) D.t.f i hi
  have q2 := side_term (n := n) (s2 := s2) (W := W) D.t.g j hj
  have q3 := side_term (n := n) (s2 := s2) (W := W) D.t.h k hk
  have hm' : (m : ℝ) ≤ _ := Nat.cast_le.mpr hm
  unfold vl at hm'
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, lin1_cast a1 a2 a3, en_sl (wo14 _ _), en_sl (wo14 _ _), en_sl (wo14 _ _)] at hm'
  change (m : ℝ) ≤ 1152921504606846976 + ((D.C i j k).a * wR W D.t.a + (D.C i j k).b * wR W D.t.b + (D.C i j k).c * wR W D.t.c) + (8192 * s2 + (if i = true then sgn D.t.f * (wR W (n + D.t.x) * s2) else 0) +
    (8192 * s2 + (if j = true then sgn D.t.g * (wR W (n + D.t.y) * s2) else 0) + (8192 * s2 + (if k = true then sgn D.t.h * (wR W (n + D.t.z) * s2) else 0)))) at hm'
  have t1 := ang_term (w := wR W D.t.a) c.a
  have t2 := ang_term (w := wR W D.t.b) c.b
  have t3 := ang_term (w := wR W D.t.c) c.c
  unfold gF gT
  simp only [fcT]
  rw [k1, k2, k3, q1, q2, q3]
  generalize ((en i (loN st D.t.x) (hiN st D.t.x) : ℕ) / 1073741824 : ℝ) = p at *
  generalize ((en j (loN st D.t.y) (hiN st D.t.y) : ℕ) / 1073741824 : ℝ) = q at *
  generalize ((en k (loN st D.t.z) (hiN st D.t.z) : ℕ) / 1073741824 : ℝ) = r at *
  rw [angle_comm p q r, angle_comm r p q]
  unfold zz kT wA
  generalize (if i = true then (sgn D.t.f : ℝ) * (wR W (n + D.t.x) * s2) else 0) = I at *
  generalize (if j = true then (sgn D.t.g : ℝ) * (wR W (n + D.t.y) * s2) else 0) = J at *
  generalize (if k = true then (sgn D.t.h : ℝ) * (wR W (n + D.t.z) * s2) else 0) = K at *
  have fin : ((m : ℝ) - (1152921504606846976 + 24576 * s2)) ≤ (wR W D.t.a * angle p q r + wR W D.t.b * angle q p r + wR W D.t.c * angle r p q) * 4294967296 + 80 * (|wR W D.t.a| + |wR W D.t.b| + |wR W D.t.c|) + (I + J + K) := by
    linarith
  have := div_le_div_of_nonneg_right fin (by norm_num : (0:ℝ) ≤ 4294967296)
  have e : ((wR W D.t.a * angle p q r + wR W D.t.b * angle q p r + wR W D.t.c * angle r p q) * 4294967296 + 80 * (|wR W D.t.a| + |wR W D.t.b| + |wR W D.t.c|) + (I + J + K)) / 4294967296 =
      (wR W D.t.a * angle p q r + wR W D.t.b * angle q p r + wR W D.t.c * angle r p q) + 80 * (|wR W D.t.a| + |wR W D.t.b| + |wR W D.t.c|) / 4294967296 + (I / 4294967296 + J / 4294967296 + K / 4294967296) := by ring
  rw [e] at this
  linarith

/-- an end of a side is a corner of the program; if both ends are equal, the lower one -/
theorem pick {e : ℕ} (h : IvOk (loN st e) (hiN st e)) {p : ℝ} (hp : p = loR st e ∨ p = hiR st e) : ∃ i : Bool, p = (en i (loN st e) (hiN st e) : ℕ) / 1073741824 ∧ (i = true → loN st e < hiN st e) := by
  rcases hp with rfl | rfl
  · exact ⟨false, rfl, by simp⟩
  · by_cases q : loN st e < hiN st e
    · exact ⟨true, rfl, fun _ => q⟩
    · refine ⟨false, ?_, by simp⟩
      have : loN st e = hiN st e := le_antisymm h.2.1 (not_lt.mp q)
      unfold hiR; rw [← this]; rfl

/-- **a triangle in one row** -/
theorem face_lane (face : Face) (ok : TriOk n s2 st D W) : ∃ t' : Cf, (t'.k1 = sgn D.t.f * lR n s2 st W D.t.x ∧ t'.k2 = sgn D.t.g * lR n s2 st W D.t.y ∧ t'.k3 = sgn D.t.h * lR n s2 st W D.t.z) ∧
    FaceOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) t' ∧ t'.m = zz n s2 st W D.t (D.V W).m ∧ corrB (hR st) (fcT D.t) t' * 4611686018427387904 ≤ D.cor st W ∧
    EndOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) t' D.t.x (zz n s2 st W D.t (D.V W).x0) (zz n s2 st W D.t (D.V W).x1) ∧
    EndOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) t' D.t.y (zz n s2 st W D.t (D.V W).y0) (zz n s2 st W D.t (D.V W).y1) ∧
    EndOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) t' D.t.z (zz n s2 st W D.t (D.V W).z0) (zz n s2 st W D.t (D.V W).z1) := by
  obtain ⟨M1, M2, M3, hc, hf⟩ := face ok.num (fcT D.t) (wR W) (loR st) (hiR st) (hR st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have vv := fun m => val_le ok (t' := ⟨sgn D.t.f * lR n s2 st W D.t.x, sgn D.t.g * lR n s2 st W D.t.y, sgn D.t.h * lR n s2 st W D.t.z, M1, M2, M3, m⟩) rfl rfl rfl
  have en := ok.ends
  have F := hf (sgn D.t.f * lR n s2 st W D.t.x) (sgn D.t.g * lR n s2 st W D.t.y) (sgn D.t.h * lR n s2 st W D.t.z) (zz n s2 st W D.t (D.V W).m) fun p hp q hq r hr => by
    obtain ⟨i, rfl, i1⟩ := pick ok.num.ix hp
    obtain ⟨j, rfl, j1⟩ := pick ok.num.iy hq
    obtain ⟨k, rfl, k1⟩ := pick ok.num.iz hr
    refine vv _ i j k i1 j1 k1 ?_
    cases i
    · exact en.m.1.trans (en.x0 j k)
    · exact en.m.2.1.trans (en.x1 j k)
  have deg {e : ℕ} (hq : ¬ loN st e < hiN st e) (io : IvOk (loN st e) (hiN st e)) (m0 m1 : ℝ) (t' : Cf) (he : e = D.t.x ∨ e = D.t.y ∨ e = D.t.z) : EndOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) t' e m0 m1 := by
    intro x h1 h2 h3
    have eq : hiR st e = loR st e := by unfold hiR loR; rw [le_antisymm (not_lt.mp hq) io.2.1]
    have hx : x e ∈ Icc (loR st e) (hiR st e) := by rcases he with rfl | rfl | rfl <;> assumption
    have : x e = loR st e := le_antisymm (hx.2.trans eq.le) hx.1
    rw [this, eq]; simp
  refine ⟨_, ⟨rfl, rfl, rfl⟩, F, rfl, hc, ?_, ?_, ?_⟩
  · by_cases q : loN st D.t.x < hiN st D.t.x
    · refine F.end1 (fun y hy z hz => ?_) (fun y hy z hz => ?_) <;> obtain ⟨j, rfl, j1⟩ := pick ok.num.iy hy <;> obtain ⟨k, rfl, k1⟩ := pick ok.num.iz hz
      · exact vv _ false j k (by simp) j1 k1 (en.x0 j k)
      · exact vv _ true j k (fun _ => q) j1 k1 (en.x1 j k)
    · exact deg q ok.num.ix _ _ _ (.inl rfl)
  · by_cases q : loN st D.t.y < hiN st D.t.y
    · refine F.end2 (fun z hz x hx => ?_) (fun z hz x hx => ?_) <;> obtain ⟨i, rfl, i1⟩ := pick ok.num.ix hx <;> obtain ⟨k, rfl, k1⟩ := pick ok.num.iz hz
      · exact vv _ i false k i1 (by simp) k1 (en.y0 i k)
      · exact vv _ i true k i1 (fun _ => q) k1 (en.y1 i k)
    · exact deg q ok.num.iy _ _ _ (.inr (.inl rfl))
  · by_cases q : loN st D.t.z < hiN st D.t.z
    · refine F.end3 (fun x hx y hy => ?_) (fun x hx y hy => ?_) <;> obtain ⟨i, rfl, i1⟩ := pick ok.num.ix hx <;> obtain ⟨j, rfl, j1⟩ := pick ok.num.iy hy
      · exact vv _ i j false i1 j1 (by simp) (en.z0 i j)
      · exact vv _ i j true i1 j1 (fun _ => q) (en.z1 i j)
    · exact deg q ok.num.iz _ _ _ (.inr (.inr rfl))
end face

/-! ## the geometry -/

theorem geo_in {G : Geo} (geo : geoOk G = true) : ∀ t ∈ G.T, TrIn G.n G.E t := by
  simp only [geoOk, Bool.and_eq_true, List.all_eq_true, ndE, Nat.blt_eq] at geo
  exact geo.1

/-- the two triangles of an edge have opposite signs -/
theorem lin0 {G : Geo} (geo : geoOk G = true) (L : ℕ → ℝ) : (G.T.map fun t => (sgn t.f : ℝ) * L t.x + sgn t.g * L t.y + sgn t.h * L t.z).sum = 0 := by
  have inn := geo_in geo
  simp only [geoOk, Bool.and_eq_true, List.all_eq_true, ndE, Nat.beq_eq_true_eq] at geo
  have cnt := geo.2
  set S := G.T.flatMap fun t => [(t.x, t.f), (t.y, t.g), (t.z, t.h)] with hS
  have rng : ∀ a ∈ S, a.1 < G.E := fun a ha => by
    obtain ⟨t, ht, h⟩ := List.mem_flatMap.mp ha
    obtain ⟨-, -, -, h1, h2, h3⟩ := inn t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have c1 : ∀ a : ℕ × Bool, a.1 < G.E → S.count a = 1 := fun a ha => by
    obtain ⟨e, b⟩ := a
    have := cnt e (List.mem_range.mpr ha)
    cases b
    · exact Nat.eq_of_beq_eq_true this.2
    · exact Nat.eq_of_beq_eq_true this.1
  have nd1 : S.Nodup := List.nodup_iff_count_le_one.mpr fun a => by
    by_cases h : a ∈ S
    · exact (c1 a (rng a h)).le
    · rw [List.count_eq_zero_of_not_mem h]; exact zero_le_one
  have perm : S.Perm ((List.range G.E).product [true, false]) := (List.perm_ext_iff_of_nodup nd1 (List.nodup_range.product (by decide))).mpr fun a => by
    rw [List.mem_product, List.mem_range]
    constructor
    · intro h; exact ⟨rng a h, by cases a.2 <;> simp⟩
    · intro h; exact List.count_pos_iff.mp (by rw [c1 a h.1]; exact one_pos)
  have e1 : (G.T.map fun t => (sgn t.f : ℝ) * L t.x + sgn t.g * L t.y + sgn t.h * L t.z).sum = (S.map fun a => (sgn a.2 : ℝ) * L a.1).sum := by
    rw [hS]
    generalize G.T = T
    induction T with
    | nil => rfl
    | cons t T ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih, List.map_cons, List.sum_cons]; simp [add_assoc]
  rw [e1, (perm.map _).sum_eq]
  generalize List.range G.E = r
  induction r with
  | nil => rfl
  | cons e r ih =>
    rw [show (e :: r).product [true, false] = [(e, true), (e, false)] ++ r.product [true, false] from rfl, List.map_append, List.sum_append, ih]
    simp [sgn]

/-! ## the sums of a row -/
theorem tot_le {off : ℝ} {m c : TD → ℕ} {κ g : TD → ℝ} : ∀ {Ds : List TD}, (∀ D ∈ Ds, ((m D : ℝ) - off) / 4294967296 - (c D : ℝ) / 4611686018427387904 + κ D ≤ g D) →
    ((Ds.map m).sum : ℝ) / 4294967296 - Ds.length * off / 4294967296 - ((Ds.map c).sum : ℝ) / 4611686018427387904 + (Ds.map κ).sum ≤ (Ds.map g).sum
  | [], _ => by simp
  | D :: Ds, h => by
    have ih := tot_le (Ds := Ds) fun D hD => h D (List.mem_cons_of_mem _ hD)
    have h0 := h D List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have e : ((Ds.length : ℝ) + 1) * off / 4294967296 = Ds.length * off / 4294967296 + off / 4294967296 := by ring
    rw [e, add_div, add_div]
    rw [sub_div] at h0
    linarith

theorem sum_wR (W : ℕ) : ∀ vs : List ℕ, (vs.map (wR W)).sum = ((vs.map fun v => wo 14 v W).sum : ℝ) - 8192 * vs.length
  | [] => by simp
  | v :: vs => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_wR W vs, Nat.cast_add, Nat.cast_one, wR]; ring

theorem abs1_cast (W v : ℕ) : (abs1 (wo 14 v W) : ℝ) = |wR W v| := by
  unfold abs1 wR
  rcases le_total (wo 14 v W) 8192 with h | h
  · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h, abs_of_nonpos (by have : (wo 14 v W : ℝ) ≤ 8192 := by exact_mod_cast h
                                                                         linarith)]
    push_cast; ring
  · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h, abs_of_nonneg (by have : (8192 : ℝ) ≤ wo 14 v W := by exact_mod_cast h
                                                                         linarith)]
    push_cast; ring

theorem two_pi : (28976077832308491369 : ℝ) ≤ 2 * π * 4611686018427387904 ∧ 2 * π * 4611686018427387904 ≤ 28976077832308491370 := by
  have a := pi_gt_d20
  have b := pi_lt_d20
  constructor <;> norm_num at * <;> linarith

section row
variable {G : Geo} (geo : geoOk G = true) {x : ℕ → ℝ} (sys : SysG G x) {st : List Iv} (len : st.length = G.E) (inb : InB st x) {s2 W : ℕ} {Ds : List TD} (e : Ds.map TD.t = G.T)
  {cf : TD → Cf} (hcf : ∀ D ∈ Ds, ((cf D).k1 = sgn D.t.f * lR G.n s2 st W D.t.x ∧ (cf D).k2 = sgn D.t.g * lR G.n s2 st W D.t.y ∧ (cf D).k3 = sgn D.t.h * lR G.n s2 st W D.t.z) ∧
    FaceOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) (cf D) ∧ (cf D).m = zz G.n s2 st W D.t (D.V W).m ∧ corrB (hR st) (fcT D.t) (cf D) * 4611686018427387904 ≤ D.cor st W)
include geo e hcf

/-- the total of a row against the numbers of the program -/
theorem total_le : ((Pf G.n Ds W : ℝ) - Nf G.n s2 st Ds W) / 4611686018427387904 ≤ (Ds.map fun D => (cf D).m - corrB (hR st) (fcT D.t) (cf D)).sum - 2 * π * ((List.range G.n).map (wR W)).sum := by
  have z : (Ds.map fun D => kT G.n s2 st W D.t).sum = 0 := by
    have := lin0 geo fun e => lR G.n s2 st W e * loR st e
    rw [← e, List.map_map] at this; exact this
  have t := tot_le (Ds := Ds) (off := 1152921504606846976 + 24576 * s2) (m := fun D => (D.V W).m) (c := fun D => D.co st W) (κ := fun D => kT G.n s2 st W D.t) (g := fun D => (cf D).m - corrB (hR st) (fcT D.t) (cf D)) fun D hD => by
    obtain ⟨-, -, a, b⟩ := hcf D hD
    rw [a]
    have b' : corrB (hR st) (fcT D.t) (cf D) ≤ (D.cor st W : ℝ) / 4611686018427387904 := by rw [le_div_iff₀ (by norm_num)]; exact b
    have c : (D.co st W : ℝ) / 4611686018427387904 = (D.cor st W : ℝ) / 4611686018427387904 + 80 * wA W D.t / 4294967296 := by
      unfold TD.co wA; push_cast; rw [abs1_cast, abs1_cast, abs1_cast]; ring
    rw [c]; unfold zz; linarith
  rw [z, add_zero] at t
  refine le_trans ?_ (sub_le_sub_right t _)
  rw [sum_wR, List.length_range]
  unfold Pf Nf
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨p1, p2⟩ := two_pi
  generalize (((List.map (fun D : TD => (D.V W).m) Ds).sum : ℕ) : ℝ) = m
  generalize (((List.map (fun D : TD => D.co st W) Ds).sum : ℕ) : ℝ) = c
  have S0 : (0:ℝ) ≤ (((List.range G.n).map fun v => wo 14 v W).sum : ℕ) := Nat.cast_nonneg _
  generalize (((List.map (fun v => wo 14 v W) (List.range G.n)).sum : ℕ) : ℝ) = S at *
  have n0 : (0:ℝ) ≤ G.n := Nat.cast_nonneg _
  have q1 := mul_le_mul_of_nonneg_right p2 S0
  have q2 := mul_le_mul_of_nonneg_right p1 n0
  rw [div_le_iff₀ (by norm_num)]
  have ex : (m / 4294967296 - Ds.length * (1152921504606846976 + 24576 * s2) / 4294967296 - c / 4611686018427387904 - 2 * π * (S - 8192 * G.n)) * 4611686018427387904 =
      1073741824 * m - Ds.length * 1073741824 * (1152921504606846976 + 24576 * s2) - c - 2 * π * 4611686018427387904 * S + 8192 * (2 * π * 4611686018427387904 * G.n) := by ring
  rw [ex]; linarith

include len inb in
theorem box_of (t : Tr) (ht : t ∈ G.T) : x t.x ∈ Icc (loR st t.x) (hiR st t.x) ∧ x t.y ∈ Icc (loR st t.y) (hiR st t.y) ∧ x t.z ∈ Icc (loR st t.z) (hiR st t.z) := by
  obtain ⟨-, -, -, h1, h2, h3⟩ := geo_in geo t ht
  have k (e : ℕ) (he : e < G.E) : x e ∈ Icc (loR st e) (hiR st e) := by
    obtain ⟨a, b⟩ := inb e (len ▸ he)
    exact ⟨(div_le_iff₀ (by norm_num)).mpr a, (le_div_iff₀ (by norm_num)).mpr b⟩
  exact ⟨k _ h1, k _ h2, k _ h3⟩

theorem lin_row (y : ℕ → ℝ) : (Ds.map fun D => (cf D).k1 * y D.t.x + (cf D).k2 * y D.t.y + (cf D).k3 * y D.t.z).sum = 0 := by
  have := lin0 geo fun e => lR G.n s2 st W e * y e
  rw [← e, List.map_map] at this
  rw [← this]; congr 1
  refine List.map_congr_left fun D hD => ?_
  obtain ⟨⟨a, b, c⟩, -⟩ := hcf D hD
  simp only [Function.comp]; rw [a, b, c]; ring

include sys len inb

theorem dead_row (h : Nf G.n s2 st Ds W < Pf G.n Ds W) : False := by
  have t := total_le geo e hcf
  have p : (0:ℝ) < ((Pf G.n Ds W : ℝ) - Nf G.n s2 st Ds W) / 4611686018427387904 := div_pos (sub_pos.mpr (by exact_mod_cast h)) (by norm_num)
  refine row_dead (R := Ds.map fun D => (fcT D.t, cf D)) (w := wR W) (lo := loR st) (hi := hiR st) (h := hR st) (x := x) (K := 0) (A := 2 * π * ((List.range G.n).map (wR W)).sum) ?_ ?_ ?_ ?_ ?_
  · intro s hs; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hs; exact (hcf D hD).2.1
  · intro s hs; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hs; exact box_of geo len inb e hcf D.t (e ▸ List.mem_map.mpr ⟨D, hD, rfl⟩)
  · have := sys (wR W); rw [← e, List.map_map] at this; rw [List.map_map]; exact this
  · rw [List.map_map]; exact (lin_row geo e hcf x).le
  · rw [List.map_map, add_zero]; simp only [Function.comp_def]; linarith

theorem ends_row {D1 D2 : List TD} {D : TD} (eD : Ds = D1 ++ D :: D2) {i a b : ℕ} (hi : i < G.E) (en : EndOk (wR W) (loR st) (hiR st) (hR st) (fcT D.t) (cf D) i (zz G.n s2 st W D.t a) (zz G.n s2 st W D.t b)) {u v : ℝ}
    (hu : u ≤ ((Pf G.n Ds W : ℝ) - Nf G.n s2 st Ds W) / 4611686018427387904 + ((a : ℝ) - (D.V W).m) / 4294967296)
    (hv : v ≤ ((Pf G.n Ds W : ℝ) - Nf G.n s2 st Ds W) / 4611686018427387904 + ((b : ℝ) - (D.V W).m) / 4294967296) : (hiR st i - x i) * u + (x i - loR st i) * v ≤ 0 := by
  have t := total_le geo e hcf
  have perm : Ds.Perm (D :: (D1 ++ D2)) := by rw [eD]; exact List.perm_middle
  have mD : D ∈ Ds := by rw [eD]; simp
  have m := (hcf D mD).2.2.1
  rw [(perm.map _).sum_eq, List.map_cons, List.sum_cons, m] at t
  have zd (a : ℕ) : zz G.n s2 st W D.t a = zz G.n s2 st W D.t (D.V W).m + ((a : ℝ) - (D.V W).m) / 4294967296 := by unfold zz; ring
  obtain ⟨b1, b2⟩ := inb i (len ▸ hi)
  refine row_ends (R := Ds.map fun D => (fcT D.t, cf D)) (R' := (D1 ++ D2).map fun D => (fcT D.t, cf D)) (s := (fcT D.t, cf D)) (w := wR W) (lo := loR st) (hi := hiR st) (h := hR st) (x := x) (perm.map _) ?_ en
    ⟨(div_le_iff₀ (by norm_num)).mpr b1, (le_div_iff₀ (by norm_num)).mpr b2⟩ ?_ (A := 2 * π * ((List.range G.n).map (wR W)).sum) ?_ ?_ ?_ ?_
  · intro s hs; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hs; exact (hcf D (perm.symm.subset (List.mem_cons_of_mem _ hD))).2.1
  · intro s hs; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hs; exact box_of geo len inb e hcf D.t (e ▸ List.mem_map.mpr ⟨D, hD, rfl⟩)
  · have := sys (wR W); rw [← e, List.map_map] at this; rw [List.map_map]; exact this
  · rw [List.map_map]; exact lin_row geo e hcf x
  · rw [List.map_map, zd a]; simp only [Function.comp_def]; linarith
  · rw [List.map_map, zd b]; simp only [Function.comp_def]; linarith
end row

/-! ## the new ends -/

theorem bnot_true {b : Bool} : (!b) = true ↔ b = false := by cases b <;> simp

theorem newEnd_sound {R : List Rec} {P N : ℕ} {st : List Iv} {r : ℕ} {p : Up} {k : ℕ → Bool} {a b P0 N0 : ℕ} (ha : gt r (R.getD p.p ⟨0, 0⟩).l = a) (hb : gt r (R.getD p.p ⟨0, 0⟩).u = b) (hP : gt r P = P0) (hN : gt r N = N0)
    {x : ℝ} (hlh : loN st p.i ≤ hiN st p.i)
    (key : ∀ u v : ℝ, u ≤ ((P0 : ℝ) - N0) / 4611686018427387904 + ((a : ℝ) - (min a b : ℕ)) / 4294967296 → v ≤ ((P0 : ℝ) - N0) / 4611686018427387904 + ((b : ℝ) - (min a b : ℕ)) / 4294967296 →
      (hiR st p.i - x) * u + (x - loR st p.i) * v ≤ 0) (h : newEnd R P N st r p k = true) :
    ∃ v : ℕ, k v = true ∧ (p.s = true → x * 1073741824 ≤ v) ∧ (p.s = false → (v : ℝ) ≤ x * 1073741824) := by
  unfold newEnd at h
  simp only [fcE] at h
  rw [ha, hb, hP, hN] at h
  change (match p.s with
    | false => nd (Nat.blt a b |>.not) <| nd (Nat.blt N0 (P0 + 1073741824 * (a - b))) <| nd (Nat.ble (P0 + 1073741824 * (a - b) - N0) (1073741824 * (a - b))) <|
        k (loN st p.i + (hiN st p.i - loN st p.i) * (P0 + 1073741824 * (a - b) - N0) / (1073741824 * (a - b)))
    | true => nd (Nat.blt b a |>.not) <| nd (Nat.blt N0 (P0 + 1073741824 * (b - a))) <| nd (Nat.ble (P0 + 1073741824 * (b - a) - N0) (1073741824 * (b - a))) <|
        k (hiN st p.i - (hiN st p.i - loN st p.i) * (P0 + 1073741824 * (b - a) - N0) / (1073741824 * (b - a)))) = true at h
  cases s : p.s with
  | false =>
    rw [s] at h
    simp only [ndE, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.ble_eq, not_lt] at h
    obtain ⟨h1, h2, h3, h⟩ := h
    refine ⟨_, h, by simp, fun _ => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    rw [Nat.add_sub_cancel_left] at *
    obtain ⟨U, hU⟩ : ∃ U, P0 + 1073741824 * d = N0 + U := ⟨P0 + 1073741824 * d - N0, by omega⟩
    have hs : P0 + 1073741824 * d - N0 = U := by omega
    rw [hs] at h3 ⊢
    have U0 : 0 < U := by omega
    have dpos : 0 < d := by omega
    have hU' : (P0 : ℝ) + 1073741824 * d = N0 + U := by exact_mod_cast hU
    have dr : (0:ℝ) < d := by exact_mod_cast dpos
    have k1 := key ((U : ℝ) / 4611686018427387904) (((U : ℝ) - 1073741824 * d) / 4611686018427387904) (by rw [Nat.min_eq_right (by omega)]; push_cast; rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith)
      (by rw [Nat.min_eq_right (by omega)]; rw [sub_self, zero_div, add_zero]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num))
    have q := Nat.div_mul_le_self ((hiN st p.i - loN st p.i) * U) (1073741824 * d)
    generalize (hiN st p.i - loN st p.i) * U / (1073741824 * d) = Q at *
    have q' : (Q : ℝ) * (1073741824 * d) ≤ ((hiN st p.i : ℝ) - loN st p.i) * U := by
      have : ((Q * (1073741824 * d) : ℕ) : ℝ) ≤ (((hiN st p.i - loN st p.i) * U : ℕ) : ℝ) := by exact_mod_cast q
      rw [Nat.cast_mul (hiN st p.i - loN st p.i), Nat.cast_sub hlh] at this; push_cast at this; exact this
    have := ends_lo (n := ((loN st p.i + Q : ℕ) : ℝ) / 1073741824) k1 (div_lt_div_of_pos_right (by linarith) (by norm_num)) (by
      unfold hiR loR
      have e1 : ((loN st p.i + Q : ℕ) : ℝ) / 1073741824 * ((U : ℝ) / 4611686018427387904 - ((U : ℝ) - 1073741824 * d) / 4611686018427387904) = (loN st p.i * (1073741824 * d) + Q * (1073741824 * d)) / (1073741824 * 4611686018427387904) := by push_cast; ring
      have e2 : (hiN st p.i : ℝ) / 1073741824 * ((U : ℝ) / 4611686018427387904) - (loN st p.i : ℝ) / 1073741824 * (((U : ℝ) - 1073741824 * d) / 4611686018427387904) =
        (loN st p.i * (1073741824 * d) + ((hiN st p.i : ℝ) - loN st p.i) * U) / (1073741824 * 4611686018427387904) := by ring
      rw [e1, e2]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num))
    rwa [div_le_iff₀ (by norm_num)] at this
  | true =>
    rw [s] at h
    simp only [ndE, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq, Nat.ble_eq, not_lt] at h
    obtain ⟨h1, h2, h3, h⟩ := h
    refine ⟨_, h, fun _ => ?_, by simp⟩
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    rw [Nat.add_sub_cancel_left] at *
    obtain ⟨U, hU⟩ : ∃ U, P0 + 1073741824 * d = N0 + U := ⟨P0 + 1073741824 * d - N0, by omega⟩
    have hs : P0 + 1073741824 * d - N0 = U := by omega
    rw [hs] at h3 ⊢
    have U0 : 0 < U := by omega
    have dpos : 0 < d := by omega
    have hU' : (P0 : ℝ) + 1073741824 * d = N0 + U := by exact_mod_cast hU
    have dr : (0:ℝ) < d := by exact_mod_cast dpos
    have k1 := key (((U : ℝ) - 1073741824 * d) / 4611686018427387904) ((U : ℝ) / 4611686018427387904)
      (by rw [Nat.min_eq_left (by omega)]; rw [sub_self, zero_div, add_zero]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num))
      (by rw [Nat.min_eq_left (by omega)]; push_cast; rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith)
    have q := Nat.div_mul_le_self ((hiN st p.i - loN st p.i) * U) (1073741824 * d)
    have ql : (hiN st p.i - loN st p.i) * U / (1073741824 * d) ≤ hiN st p.i := (Nat.div_le_of_le_mul (by rw [mul_comm]; exact Nat.mul_le_mul_right _ h3)).trans (Nat.sub_le _ _)
    generalize (hiN st p.i - loN st p.i) * U / (1073741824 * d) = Q at *
    have q' : (Q : ℝ) * (1073741824 * d) ≤ ((hiN st p.i : ℝ) - loN st p.i) * U := by
      have : ((Q * (1073741824 * d) : ℕ) : ℝ) ≤ (((hiN st p.i - loN st p.i) * U : ℕ) : ℝ) := by exact_mod_cast q
      rw [Nat.cast_mul (hiN st p.i - loN st p.i), Nat.cast_sub hlh] at this; push_cast at this; exact this
    have := ends_hi (n := ((hiN st p.i - Q : ℕ) : ℝ) / 1073741824) k1 (div_lt_div_of_pos_right (by linarith) (by norm_num)) (by
      unfold hiR loR
      have e1 : ((hiN st p.i - Q : ℕ) : ℝ) / 1073741824 * ((U : ℝ) / 4611686018427387904 - ((U : ℝ) - 1073741824 * d) / 4611686018427387904) = (hiN st p.i * (1073741824 * d) - Q * (1073741824 * d)) / (1073741824 * 4611686018427387904) := by
        rw [Nat.cast_sub ql]; ring
      have e2 : (loN st p.i : ℝ) / 1073741824 * ((U : ℝ) / 4611686018427387904) - (hiN st p.i : ℝ) / 1073741824 * (((U : ℝ) - 1073741824 * d) / 4611686018427387904) =
        (hiN st p.i * (1073741824 * d) - ((hiN st p.i : ℝ) - loN st p.i) * U) / (1073741824 * 4611686018427387904) := by ring
      rw [e1, e2]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num))
    rwa [le_div_iff₀ (by norm_num)] at this

theorem newEnds_sound {R : List Rec} {P N : ℕ} {st0 : List Iv} {x : ℕ → ℝ} {k : List Iv → Bool} : ∀ {L : List Up} {r : ℕ} {st : List Iv},
    (∀ j (h : j < L.length) (k : ℕ → Bool), newEnd R P N st0 (r + j) L[j] k = true → ∃ v : ℕ, k v = true ∧ (L[j].s = true → x L[j].i * 1073741824 ≤ v) ∧ (L[j].s = false → (v : ℝ) ≤ x L[j].i * 1073741824)) →
    InB st x → newEnds R P N st0 L r st k = true → ∃ st', st'.length = st.length ∧ InB st' x ∧ k st' = true
  | [], _, st, _, b, h => ⟨st, rfl, b, h⟩
  | p :: L, r, st, H, b, h => by
    change newEnd R P N st0 r p (fun v => newEnds R P N st0 L (r + 1) (upd st p v) k) = true at h
    obtain ⟨v, h, v1, v2⟩ := H 0 (by simp) _ h
    simp only [List.getElem_cons_zero] at v1 v2
    have H' : ∀ j (h : j < L.length) (k : ℕ → Bool), newEnd R P N st0 (r + 1 + j) L[j] k = true → ∃ v : ℕ, k v = true ∧ (L[j].s = true → x L[j].i * 1073741824 ≤ v) ∧ (L[j].s = false → (v : ℝ) ≤ x L[j].i * 1073741824) :=
      fun j hj k h => by
        have := H (j + 1) (by simpa using hj) k (by rw [show r + (j + 1) = r + 1 + j by ring]; simpa using h)
        simpa using this
    unfold upd at h
    cases s : p.s with
    | true =>
      rw [s] at h
      obtain ⟨st', a, c, d⟩ := newEnds_sound H' (b.setHi fun _ => v1 s) h
      exact ⟨st', a.trans (setHi_len _ _ _), c, d⟩
    | false =>
      rw [s] at h
      obtain ⟨st', a, c, d⟩ := newEnds_sound H' (b.setLo fun _ => v2 s) h
      exact ⟨st', a.trans (setLo_len _ _ _), c, d⟩

/-! ## the step -/

/-- **The step is sound.** -/
instance : Inhabited Cf := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

theorem step_of_face (face : Face) {G : Geo} (geo : geoOk G = true) {tab : List Rf} (tb : tabOk tab = true) {x : ℕ → ℝ} (sys : SysG G x) : StepOk G.E (Stp.run G tab) x := fun p st k len inb h => by
  obtain ⟨Ds, e, ok, h1, h3, h4, h5, up, h⟩ := run_data (geo_in geo) tb h
  have hs : 2 ^ p.s ≤ 2 ^ 40 := Nat.pow_le_pow_right (by norm_num) h1
  have bP : ∀ W ∈ p.rows, Pf G.n Ds W < Tammes.Loc.K.Ps.B := fun W hW => Pf_lt h4 h5 fun D hD => ok D hD W hW
  have bN : ∀ W ∈ p.rows, Nf G.n (2 ^ p.s) st Ds W < Tammes.Loc.K.Ps.B := fun W hW => Nf_lt h4 hs h5 fun D hD => ok D hD W hW
  have row (W) (hW : W ∈ p.rows) := fun D hD => face_lane face (ok D hD W hW)
  cases d : p.dead with
  | true =>
    exfalso
    rw [d] at h
    rcases Nat.eq_zero_or_pos p.rows.length with z | z
    · have : p.rows = [] := List.eq_nil_of_length_eq_zero z
      rw [this] at h
      simp only [Tammes.Loc.K.Ps.pk_nil, Nat.blt_eq] at h
      exact lt_irrefl _ h
    · have r : Nat.sub p.rows.length 1 < p.rows.length := Nat.sub_lt z one_pos
      simp only at h
      rw [gt_lane bP r, gt_lane bN r, Nat.blt_eq] at h
      have hr := row _ (List.getElem_mem r)
      choose! cf hcf using hr
      exact dead_row geo sys len inb e (fun D hD => ⟨(hcf D hD).1, (hcf D hD).2.1, (hcf D hD).2.2.1, (hcf D hD).2.2.2.1⟩) h
  | false =>
    rw [d] at h
    simp only at h
    refine Exists.elim (newEnds_sound (x := x) (fun j hj k h => ?key) inb h) fun st' q => ?main
    case main => obtain ⟨a, b, c⟩ := q; rw [stC_eq] at c; exact ⟨st', a.trans len, b, c⟩
    case key =>
      rw [Nat.zero_add] at h
      have hj' : j < p.rows.length := hj.trans_le h3
      have hW := List.getElem_mem hj'
      have hr := row _ hW
      choose! cf hcf using hr
      have hcf' := fun D hD => And.intro (hcf D hD).1 (And.intro (hcf D hD).2.1 (And.intro (hcf D hD).2.2.1 (hcf D hD).2.2.2.1))
      have iu := up _ (List.getElem_mem hj)
      rw [← e] at iu
      obtain ⟨D1, D, D2, eD, alt⟩ := isSide_sound (l := p.rows) iu
      have mD : D ∈ Ds := by rw [eD]; simp
      have okD := ok D mD _ hW
      have inD := geo_in geo D.t (e ▸ List.mem_map.mpr ⟨D, mD, rfl⟩)
      obtain ⟨-, -, -, -, c1, c2, c3⟩ := hcf D mD
      have lane {f : ℕ → ℕ} (hf : ∀ W ∈ p.rows, f W ≤ 2 ^ 62) := gt_lane (fun W hW => (hf W hW).trans_lt (by rw [Tammes.Loc.K.Ps.B_eq]; norm_num)) hj'
      have big (W) (hW : W ∈ p.rows) := (ok D mD W hW).ends.big
      have fin {i a b : ℕ} (hi : i < G.E) (en : EndOk (wR p.rows[j]) (loR st) (hiR st) (hR st) (fcT D.t) (cf D) i (zz G.n (2 ^ p.s) st p.rows[j] D.t a) (zz G.n (2 ^ p.s) st p.rows[j] D.t b))
          (ma : (D.V p.rows[j]).m ≤ a) (mb : (D.V p.rows[j]).m ≤ b) (u v : ℝ)
          (hu : u ≤ ((Pf G.n Ds p.rows[j] : ℝ) - Nf G.n (2 ^ p.s) st Ds p.rows[j]) / 4611686018427387904 + ((a : ℝ) - (min a b : ℕ)) / 4294967296)
          (hv : v ≤ ((Pf G.n Ds p.rows[j] : ℝ) - Nf G.n (2 ^ p.s) st Ds p.rows[j]) / 4611686018427387904 + ((b : ℝ) - (min a b : ℕ)) / 4294967296) : (hiR st i - x i) * u + (x i - loR st i) * v ≤ 0 := by
        have mm : ((D.V p.rows[j]).m : ℝ) ≤ (min a b : ℕ) := by exact_mod_cast le_min ma mb
        refine ends_row geo sys len inb e hcf' eD hi en (hu.trans ?_) (hv.trans ?_)
        · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) _
        · exact add_le_add_right (div_le_div_of_nonneg_right (by linarith) (by norm_num)) _
      have em := okD.ends.m
      rcases alt with ⟨ei, er⟩ | ⟨ei, er⟩ | ⟨ei, er⟩
      · exact newEnd_sound (a := (D.V p.rows[j]).x0) (b := (D.V p.rows[j]).x1) (by rw [er]; exact lane fun W hW => (big W hW).1) (by rw [er]; exact lane fun W hW => (big W hW).2.1) (gt_lane bP hj') (gt_lane bN hj') (by rw [ei]; exact okD.num.ix.2.1)
          (by rw [ei]; exact fin inD.2.2.2.1 c1 em.1 em.2.1) h
      · exact newEnd_sound (a := (D.V p.rows[j]).y0) (b := (D.V p.rows[j]).y1) (by rw [er]; exact lane fun W hW => (big W hW).2.2.1) (by rw [er]; exact lane fun W hW => (big W hW).2.2.2.1) (gt_lane bP hj') (gt_lane bN hj') (by rw [ei]; exact okD.num.iy.2.1)
          (by rw [ei]; exact fin inD.2.2.2.2.1 c2 em.2.2.1 em.2.2.2.1) h
      · exact newEnd_sound (a := (D.V p.rows[j]).z0) (b := (D.V p.rows[j]).z1) (by rw [er]; exact lane fun W hW => (big W hW).2.2.2.2.1) (by rw [er]; exact lane fun W hW => (big W hW).2.2.2.2.2) (gt_lane bP hj') (gt_lane bN hj') (by rw [ei]; exact okD.num.iz.2.1)
          (by rw [ei]; exact fin inD.2.2.2.2.2 c3 em.2.2.2.2.1 em.2.2.2.2.2) h

end Lines.TriS
#print axioms Lines.TriS.step_of_face

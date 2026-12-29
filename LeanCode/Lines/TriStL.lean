import Lines.TriLn
import Tammes.LocFastP

/-! # All rows of a state at once: the lanes of `Lines/TriStK.lean`

A number holds one lane of 160 bits for every row (`pk l f`: the lanes `f W`, `W` in the list `l` of the rows). `tri2_sound`: what the program shows about a triangle, for every row: `TriNum` (`Lines/TriLn.lean`)
and lower bounds of the values at both ends of the three sides (`ValOk`). -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set
open Tammes.Loc.K.Ps (fc nd ones col mm mn2 HB B pk wo pk_add pk_mul pk_one pk_sub pk_cons pk_nil pk_congr nadd nmul nsub mm_eq mn2_eq ones_eq col_eq wo_lt HB_eq B_eq B_two HB_pos)

variable {l : List ℕ}

theorem fcE {α : Type} (e : ℕ) (f : ℕ → α) : fc e f = f e := Tammes.Loc.K.Ps.fc_eq e f
theorem ndE {a b : Bool} : nd a b = true ↔ a = true ∧ b = true := Tammes.Loc.K.Ps.nd_iff

theorem mnx_eq {f g : ℕ → ℕ} (hf : ∀ W ∈ l, f W < HB) (hg : ∀ W ∈ l, g W < HB) :
    mnN (HB * ones l) (pk l f) (pk l g) = (pk l fun W => min (f W) (g W)) ∧ mxN (HB * ones l) (pk l f) (pk l g) = pk l fun W => max (f W) (g W) := by
  have e (k : ℕ → ℕ → Bool) : mm (HB * ones l) (pk l f) (pk l g) k = k (mnN (HB * ones l) (pk l f) (pk l g)) (mxN (HB * ones l) (pk l f) (pk l g)) := by
    unfold mm mnN mxN lx; simp only [fcE]
  have h := mm_eq hf hg fun a b => decide (a = pk l fun W => min (f W) (g W)) && decide (b = pk l fun W => max (f W) (g W))
  rw [e] at h
  simpa using h

/-- lanes below `2^100` are far from the upper bit -/
theorem small_HB {n : ℕ} (h : n ≤ 2 ^ 100) : n < HB := h.trans_lt (by rw [HB_eq]; norm_num)

theorem lin3_eq {e : Env} {fa fb fc' : ℕ → ℕ} (h1 : e.one = ones l) (hh : e.h = 8192) (ea : e.Wa = pk l fa) (eb : e.Wb = pk l fb) (ec : e.Wc = pk l fc') (a b c : ℕ) :
    lin3 e a b c = pk l fun W => lin1 (fa W) (fb W) (fc' W) a b c := by
  unfold lin3 lin1
  rw [h1, hh, ea, eb, ec]
  simp only [nadd, nmul, nsub]
  rw [pk_mul, pk_mul, pk_mul, pk_one, pk_add, pk_add, pk_add]

theorem lin1_le {Wa Wb Wc a b c : ℕ} (ha : Wa < 16384) (hb : Wb < 16384) (hc : Wc < 16384) (a1 : a ≤ 2 ^ 35) (b1 : b ≤ 2 ^ 35) (c1 : c ≤ 2 ^ 35) : lin1 Wa Wb Wc a b c ≤ 2 ^ 61 := by
  unfold lin1
  have := Nat.mul_le_mul a1 ha.le
  have := Nat.mul_le_mul b1 hb.le
  have := Nat.mul_le_mul c1 hc.le
  have : 1152921504606846976 - 8192 * (a + b + c) ≤ 1152921504606846976 := Nat.sub_le _ _
  omega

/-- the numbers of a corner are below `2^35` -/
theorem Corn.Ok.le {p q r : ℝ} {C : Corn} (k : C.Ok p q r) (hp : 1 / 2 ≤ p ∧ p ≤ 7 / 8) (hq : 1 / 2 ≤ q ∧ q ≤ 7 / 8) (hr : 1 / 2 ≤ r ∧ r ≤ 7 / 8) :
    (C.a ≤ 2 ^ 35 ∧ C.b ≤ 2 ^ 35 ∧ C.c ≤ 2 ^ 35) ∧ (C.a1 ≤ 2 ^ 35 ∧ C.b1 ≤ 2 ^ 35 ∧ C.c1 ≤ 2 ^ 35) ∧ (C.a2 ≤ 2 ^ 35 ∧ C.b2 ≤ 2 ^ 35 ∧ C.c2 ≤ 2 ^ 35) ∧ (C.a3 ≤ 2 ^ 35 ∧ C.b3 ≤ 2 ^ 35 ∧ C.c3 ≤ 2 ^ 35) := by
  have an {n : ℕ} {x y z : ℝ} (h : |(n : ℝ) - angle x y z * 4294967296| ≤ 80) : n ≤ 2 ^ 35 := by
    have a1 : angle x y z ≤ π := arccos_le_pi _
    have := (abs_le.mp h).2
    have p := pi_lt_four
    have : (n : ℝ) ≤ 2 ^ 35 := by rw [show (2:ℝ) ^ 35 = 34359738368 by norm_num]; linarith
    exact_mod_cast this
  have qn {n : ℕ} {v : ℝ} (h : |(n : ℝ) - (1 + v) * 4294967296| ≤ 32) (hv : v ≤ 6) : n ≤ 2 ^ 35 := by
    have := (abs_le.mp h).2
    have : (n : ℝ) ≤ 2 ^ 35 := by rw [show (2:ℝ) ^ 35 = 34359738368 by norm_num]; linarith
    exact_mod_cast this
  have rng {a b c : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 7 / 8) (hb : 1 / 2 ≤ b ∧ b ≤ 7 / 8) (hc : 1 / 2 ≤ c ∧ c ≤ 7 / 8) : |a - b * c| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have mr {a : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 7 / 8) : |1 - a ^ 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [ha.1, ha.2]
  have qa {x y z : ℝ} (hx : 1 / 2 ≤ x ∧ x ≤ 7 / 8) (hy : 1 / 2 ≤ y ∧ y ≤ 7 / 8) (hz : 1 / 2 ≤ z ∧ z ≤ 7 / 8) : Qa x y z ≤ 6 := by
    have : |(x - y * z) * (1 - x ^ 2) ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]; exact mul_le_one₀ (rng hx hy hz) (by positivity) (pow_le_one₀ (abs_nonneg _) (mr hx))
    unfold Qa; linarith [(abs_le.mp this).1]
  have qb {x y z : ℝ} (hx : 1 / 2 ≤ x ∧ x ≤ 7 / 8) (hy : 1 / 2 ≤ y ∧ y ≤ 7 / 8) (hz : 1 / 2 ≤ z ∧ z ≤ 7 / 8) : Qb x y z ≤ 6 := by
    have t1 : |(1 - x ^ 2) * (x - y * z) * (y - x * z)| ≤ 1 := by
      rw [abs_mul, abs_mul]; exact mul_le_one₀ (mul_le_one₀ (mr hx) (abs_nonneg _) (rng hx hy hz)) (abs_nonneg _) (rng hy hx hz)
    have d1 : |D x y z| ≤ 1 := by
      have e : D x y z = (1 - y ^ 2) * (1 - z ^ 2) - (x - y * z) ^ 2 := by unfold D; ring
      have e1 : (1 - y ^ 2) * (1 - z ^ 2) ≤ 1 := mul_le_one₀ (by nlinarith [hy.1]) (by nlinarith [hz.1, hz.2]) (by nlinarith [hz.1])
      have e2 : 0 ≤ (1 - y ^ 2) * (1 - z ^ 2) := mul_nonneg (by nlinarith [hy.1, hy.2]) (by nlinarith [hz.1, hz.2])
      have e3 : (x - y * z) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (rng hx hy hz)
      rw [e, abs_le]; constructor <;> nlinarith [sq_nonneg (x - y * z)]
    have t2 : |2 * x * (y - x * z) - z * (1 - x ^ 2)| ≤ 4 := by
      have a1 : |x * (y - x * z)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (abs_nonneg _) (rng hy hx hz)
      have a2 : |z * (1 - x ^ 2)| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]) (abs_nonneg _) (mr hx)
      rw [abs_le] at a1 a2 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    have t3 : |D x y z * (2 * x * (y - x * z) - z * (1 - x ^ 2))| ≤ 4 := by
      rw [abs_mul]; exact (mul_le_mul d1 t2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    unfold Qb; linarith [(abs_le.mp t1).2, (abs_le.mp t3).2]
  exact ⟨⟨an k.a, an k.b, an k.c⟩, ⟨qn (k.a1.trans (by norm_num)) (qa hp hr hq), qn (k.b1.trans (by norm_num)) (qb hp hr hq), qn (k.c1.trans (by norm_num)) (qb hp hq hr)⟩, ⟨qn (k.a2.trans (by norm_num)) (qb hq hr hp), qn (k.b2.trans (by norm_num)) (qa hq hp hr), qn (k.c2.trans (by norm_num)) (qb hq hp hr)⟩,
    ⟨qn (k.a3.trans (by norm_num)) (qb hr hq hp), qn (k.b3.trans (by norm_num)) (qb hr hp hq), qn (k.c3.trans (by norm_num)) (qa hr hq hp)⟩⟩

theorem half_of {x : ℕ} (h : 536870912 ≤ x ∧ x ≤ 939524096) : 1 / 2 ≤ (x : ℝ) / 1073741824 ∧ (x : ℝ) / 1073741824 ≤ 7 / 8 := by
  have a : (536870912 : ℝ) ≤ x := by exact_mod_cast h.1
  have b : (x : ℝ) ≤ 939524096 := by exact_mod_cast h.2
  constructor
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith

/-- a lane function above another one and above the values of a corner -/
def Up1 (l : List ℕ) (m m' v : ℕ → ℕ) : Prop := ∀ W ∈ l, m W ≤ m' W ∧ v W ≤ m' W ∧ m' W ≤ 2 ^ 62

/-- **one corner, all rows** -/
theorem corner_lane {H one : ℕ} {ra rb rc : Rf} {ja jb jc : ℕ} (ka : RfOk ra ja) (kb : RfOk rb jb) (kc : RfOk rc jc) (e1 : H = HB * ones l) (e2 : one = ones l) {fa fb fc' : ℕ → ℕ}
    (la : ∀ W ∈ l, fa W < 16384) (lb : ∀ W ∈ l, fb W < 16384) (lc : ∀ W ∈ l, fc' W < 16384) {x y z g s sm Ma Mb Mc : ℕ} {gf ma mb mc : ℕ → ℕ} (hg : g = pk l gf) (hA : Ma = pk l ma) (hB : Mb = pk l mb) (hC : Mc = pk l mc)
    (ba : ∀ W ∈ l, ma W ≤ 2 ^ 62) (bb : ∀ W ∈ l, mb W ≤ 2 ^ 62) (bc : ∀ W ∈ l, mc W ≤ 2 ^ 62) (hx : 536870912 ≤ x ∧ x ≤ 939524096) (hy : 536870912 ≤ y ∧ y ≤ 939524096) (hz : 536870912 ≤ z ∧ z ≤ 939524096)
    {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (h : corner ⟨H, one, 8192, pk l fa, pk l fb, pk l fc', ra, rb, rc⟩ x y z (x * x) (y * y) (z * z) g s sm Ma Mb Mc k = true) :
    ∃ C : Corn, C.Ok (x / 1073741824) (y / 1073741824) (z / 1073741824) ∧ ∃ ma' mb' mc' : ℕ → ℕ, Up1 l ma ma' (fun W => lin1 (fa W) (fb W) (fc' W) C.a1 C.b1 C.c1) ∧
      Up1 l mb mb' (fun W => lin1 (fa W) (fb W) (fc' W) C.a2 C.b2 C.c2) ∧ Up1 l mc mc' (fun W => lin1 (fa W) (fb W) (fc' W) C.a3 C.b3 C.c3) ∧
      k (pk l fun W => lin1 (fa W) (fb W) (fc' W) C.a C.b C.c + gf W) C.s (min C.s sm) (pk l ma') (pk l mb') (pk l mc') = true := by
  obtain ⟨s', a, b, c, a1, b1, c1, a2, b2, c2, a3, b3, c3, ok, h⟩ := corner_sound (e := ⟨H, one, 8192, pk l fa, pk l fb, pk l fc', ra, rb, rc⟩) ka kb kc rfl rfl rfl (half_of hx) (half_of hy) (half_of hz) h
  set C : Corn := ⟨s', a, b, c, a1, b1, c1, a2, b2, c2, a3, b3, c3⟩ with hCC
  have ok' : C.Ok (x / 1073741824) (y / 1073741824) (z / 1073741824) := ok
  obtain ⟨-, u1, u2, u3⟩ := ok'.le (half_of hx) (half_of hy) (half_of hz)
  simp only [lin3_eq (e := ⟨H, one, 8192, pk l fa, pk l fb, pk l fc', ra, rb, rc⟩) e2 rfl rfl rfl rfl] at h
  subst hg e1 hA hB hC
  have lt {a b c : ℕ} (u : a ≤ 2 ^ 35 ∧ b ≤ 2 ^ 35 ∧ c ≤ 2 ^ 35) (W) (hW : W ∈ l) : lin1 (fa W) (fb W) (fc' W) a b c ≤ 2 ^ 61 := lin1_le (la W hW) (lb W hW) (lc W hW) u.1 u.2.1 u.2.2
  have big {n : ℕ} (h : n ≤ 2 ^ 62) : n < HB := small_HB (h.trans (by norm_num))
  have mx {m : ℕ → ℕ} (bm : ∀ W ∈ l, m W ≤ 2 ^ 62) {a b c : ℕ} (u : a ≤ 2 ^ 35 ∧ b ≤ 2 ^ 35 ∧ c ≤ 2 ^ 35) :=
    (mnx_eq (l := l) (f := m) (g := fun W => lin1 (fa W) (fb W) (fc' W) a b c) (fun W hW => big (bm W hW)) fun W hW => big ((lt u W hW).trans (by norm_num))).2
  have um {m : ℕ → ℕ} (bm : ∀ W ∈ l, m W ≤ 2 ^ 62) {a b c : ℕ} (u : a ≤ 2 ^ 35 ∧ b ≤ 2 ^ 35 ∧ c ≤ 2 ^ 35) :
      Up1 l m (fun W => max (m W) (lin1 (fa W) (fb W) (fc' W) a b c)) (fun W => lin1 (fa W) (fb W) (fc' W) a b c) := fun W hW =>
    ⟨le_max_left _ _, le_max_right _ _, max_le (bm W hW) ((lt u W hW).trans (by norm_num))⟩
  rw [mx ba u1, mx bb u2, mx bc u3, pk_add] at h
  exact ⟨C, ok', _, _, _, um ba u1, um bb u2, um bc u3, h⟩

/-! ## the corrections -/

theorem sq_diff {x0 x1 : ℕ} (h : IvOk x0 x1) : (x1 - x0) * (x1 - x0) ≤ 2 ^ 58 := by
  have : x1 - x0 ≤ 2 ^ 29 := by have := h.1; have := h.2.2; omega
  exact (Nat.mul_le_mul this this).trans (by norm_num)

theorem shr_le {a n b : ℕ} (h : a ≤ b * 2 ^ n) : a >>> n ≤ b := by
  rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_of_le_mul (by rw [mul_comm]; exact h)

theorem uN_le {x1 : ℕ} (h : x1 ≤ 939524096) : uN x1 ≤ 2 ^ 36 := by
  unfold uN
  have : (1152921504606846976 + x1 * x1) >>> 28 ≤ 2 ^ 33 := shr_le (by have := Nat.mul_le_mul h h; omega)
  omega

theorem kaN_le {x0 x1 : ℕ} (h : IvOk x0 x1) : kaN x0 x1 ≤ 2 ^ 40 := by
  unfold kaN
  have := sq_diff h
  have : 33 * ((x1 - x0) * (x1 - x0)) / 21474836480 ≤ 33 * ((x1 - x0) * (x1 - x0)) := Nat.div_le_self _ _
  have : 33 * ((x1 - x0) * (x1 - x0)) / 21474836480 ≤ 2 ^ 30 := Nat.div_le_of_le_mul (by omega)
  omega

theorem kbc_le {x0 x1 y0 y1 z0 z1 ty tz : ℕ} (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1) (h1 : ty ≤ 2 ^ 34) (h2 : tz ≤ 2 ^ 34) :
    kbN x0 x1 y0 y1 z0 z1 ty tz ≤ 2 ^ 40 ∧ kcN x0 x1 y0 y1 z0 z1 ty tz ≤ 2 ^ 40 := by
  have dx := sq_diff hx
  have ey := Nat.mul_le_mul (sq_diff hy) h1
  have ez := Nat.mul_le_mul (sq_diff hz) h2
  have u := uN_le hx.2.2
  have w : 48 * x1 ≤ 2 ^ 36 := by have := hx.2.2; omega
  have a1 := Nat.mul_le_mul u ey
  have a2 := Nat.mul_le_mul w ez
  have a3 := Nat.mul_le_mul w ey
  have a4 := Nat.mul_le_mul u ez
  unfold kbN kcN
  constructor
  · have : (83010348331692982272 * ((x1 - x0) * (x1 - x0)) + (uN x1 * ((y1 - y0) * (y1 - y0) * ty) + 48 * x1 * ((z1 - z0) * (z1 - z0) * tz))) >>> 95 ≤ 2 ^ 39 := shr_le (by norm_num at *; omega)
    omega
  · have : (83010348331692982272 * ((x1 - x0) * (x1 - x0)) + (48 * x1 * ((y1 - y0) * (y1 - y0) * ty) + uN x1 * ((z1 - z0) * (z1 - z0) * tz))) >>> 95 ≤ 2 ^ 39 := shr_le (by norm_num at *; omega)
    omega

theorem abs1_le {W : ℕ} (h : W < 16384) : abs1 W ≤ 8192 := by unfold abs1; omega

/-- the inner sum of `corr1` -/
theorem inner_le {A B C M ka kb kc : ℕ} (hA : A ≤ 8192) (hB : B ≤ 8192) (hC : C ≤ 8192) (hM : M ≤ 2 ^ 62) (a : ka ≤ 2 ^ 40) (b : kb ≤ 2 ^ 40) (c : kc ≤ 2 ^ 40) : M + (ka * A + kb * B + kc * C) ≤ 2 ^ 63 := by
  have := Nat.mul_le_mul a hA
  have := Nat.mul_le_mul b hB
  have := Nat.mul_le_mul c hC
  norm_num at *; omega

theorem corr_eq {A B C M Z : ℕ → ℕ} (hA : ∀ W ∈ l, A W ≤ 8192) (hB : ∀ W ∈ l, B W ≤ 8192) (hC : ∀ W ∈ l, C W ≤ 8192) (hM : ∀ W ∈ l, M W ≤ 2 ^ 62) (hZ : ∀ W ∈ l, Z W ≤ 2 ^ 62)
    {s3 x0 x1 y0 y1 z0 z1 ty tz : ℕ} (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1) (h1 : ty ≤ 2 ^ 34) (h2 : tz ≤ 2 ^ 34) (k : ℕ → Bool) :
    corr (HB * ones l) (pk l A) (pk l B) (pk l C) (pk l M) (pk l Z) s3 x0 x1 (x1 * x1) y0 y1 z0 z1 ty tz k = k (pk l fun W => corr1 (A W) (B W) (C W) (M W) (Z W) s3 x0 x1 y0 y1 z0 z1 ty tz) := by
  have ka := kaN_le hx
  obtain ⟨kb, kc⟩ := kbc_le hx hy hz h1 h2
  have e : corr (HB * ones l) (pk l A) (pk l B) (pk l C) (pk l M) (pk l Z) s3 x0 x1 (x1 * x1) y0 y1 z0 z1 ty tz k =
      k (sgN s3 x0 x1 * (mxN (HB * ones l) (pk l M + (kaN x0 x1 * pk l A + kbN x0 x1 y0 y1 z0 z1 ty tz * pk l B + kcN x0 x1 y0 y1 z0 z1 ty tz * pk l C)) (pk l Z) - pk l Z)) := by
    unfold corr sgN kaN kbN kcN uN
    simp only [nadd, nmul, nsub]
    rfl
  rw [e, pk_mul, pk_mul, pk_mul, pk_add, pk_add, pk_add,
    (mnx_eq (fun W hW => small_HB ((inner_le (hA W hW) (hB W hW) (hC W hW) (hM W hW) ka kb kc).trans (by norm_num))) fun W hW => small_HB ((hZ W hW).trans (by norm_num))).2,
    pk_sub fun W _ => le_max_right _ _, pk_mul]
  rfl

theorem s3N_le {sm : ℕ} (h : 4503599627370496 ≤ sm) : s3N sm ≤ 2 ^ 60 := by
  have i1 : 4951760157141521099596496896 / sm + 2 ≤ 2 ^ 41 := by
    have : 4951760157141521099596496896 / sm ≤ 2 ^ 40 := Nat.div_le_of_le_mul (by calc 4951760157141521099596496896 = 4503599627370496 * 2 ^ 40 := by norm_num
                                                                                    _ ≤ sm * 2 ^ 40 := Nat.mul_le_mul_right _ h)
    omega
  have : ((4951760157141521099596496896 / sm + 2) * (4951760157141521099596496896 / sm + 2) * (4951760157141521099596496896 / sm + 2)) >>> 64 ≤ 2 ^ 59 :=
    shr_le ((Nat.mul_le_mul (Nat.mul_le_mul i1 i1) i1).trans (by norm_num))
  show ((4951760157141521099596496896 / sm + 2) * (4951760157141521099596496896 / sm + 2) * (4951760157141521099596496896 / sm + 2)) >>> 64 + 1 ≤ 2 ^ 60
  omega

theorem sgN_le {s3 x0 x1 : ℕ} (hx : IvOk x0 x1) (h : s3 ≤ 2 ^ 60) : sgN s3 x0 x1 ≤ 2 ^ 60 := by
  unfold sgN
  have m : 2 ^ 57 ≤ 1152921504606846976 - x1 * x1 := by have := Nat.mul_le_mul hx.2.2 hx.2.2; omega
  have m2 := Nat.mul_le_mul m m
  have n := Nat.mul_le_mul (Nat.mul_le_mul_left 36028797018963968 (sq_diff hx)) h
  have : 36028797018963968 * ((x1 - x0) * (x1 - x0)) * s3 / ((1152921504606846976 - x1 * x1) * (1152921504606846976 - x1 * x1)) ≤ 2 ^ 59 := by
    refine Nat.div_le_of_le_mul (n.trans ?_)
    calc 36028797018963968 * 2 ^ 58 * 2 ^ 60 = 2 ^ 57 * 2 ^ 57 * 2 ^ 59 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_right _ m2
  omega

theorem corr1_le {A B C M Z s3 x0 x1 y0 y1 z0 z1 ty tz : ℕ} (hA : A ≤ 8192) (hB : B ≤ 8192) (hC : C ≤ 8192) (hM : M ≤ 2 ^ 62) (hZ : Z ≤ 2 ^ 62) (hx : IvOk x0 x1) (hy : IvOk y0 y1) (hz : IvOk z0 z1)
    (h1 : ty ≤ 2 ^ 34) (h2 : tz ≤ 2 ^ 34) (h : s3 ≤ 2 ^ 60) : corr1 A B C M Z s3 x0 x1 y0 y1 z0 z1 ty tz ≤ 2 ^ 123 := by
  obtain ⟨kb, kc⟩ := kbc_le hx hy hz h1 h2
  have i := inner_le hA hB hC hM (kaN_le hx) kb kc
  unfold corr1
  refine (Nat.mul_le_mul (sgN_le hx h) (?_ : _ ≤ 2 ^ 63)).trans (by norm_num)
  omega

theorem zr1_le {Wa Wb Wc : ℕ} (ha : Wa < 16384) (hb : Wb < 16384) (hc : Wc < 16384) : zr1 Wa Wb Wc ≤ 2 ^ 62 := by unfold zr1; omega

/-! ## the bounds of `x - y z` -/
theorem tmx_sound {x0 x1 p0 p1 : ℕ} (hx : x1 ≤ 939524096) (hp : p1 ≤ 939524096 * 939524096) {k : ℕ → Bool} (h : tmx x0 x1 p0 p1 k = true) : ∃ t, TmOk t x0 x1 p0 p1 ∧ t ≤ 2 ^ 34 ∧ k t = true := by
  refine ⟨_, ?_, ?_, h⟩ <;> generalize hm : Bool.rec (motive := fun _ => ℕ) (Nat.sub p1 (Nat.mul 1073741824 x0)) (Nat.sub (Nat.mul 1073741824 x1) p0) (Nat.ble (Nat.sub p1 (Nat.mul 1073741824 x0)) (Nat.sub (Nat.mul 1073741824 x1) p0)) = m
  · have e : m = max (1073741824 * x1 - p0) (p1 - 1073741824 * x0) := by
      rw [← hm]
      show Bool.rec (motive := fun _ => ℕ) (p1 - 1073741824 * x0) (1073741824 * x1 - p0) (Nat.ble (p1 - 1073741824 * x0) (1073741824 * x1 - p0)) = _
      cases q : Nat.ble (p1 - 1073741824 * x0) (1073741824 * x1 - p0) with
      | true => show 1073741824 * x1 - p0 = _; exact (max_eq_left (Nat.le_of_ble_eq_true q)).symm
      | false =>
        have nl : ¬ (p1 - 1073741824 * x0 ≤ 1073741824 * x1 - p0) := fun c => by rw [Nat.ble_eq.mpr c] at q; cases q
        show p1 - 1073741824 * x0 = _
        exact (max_eq_right (not_le.mp nl).le).symm
    show TmOk (1 + m >>> 28) x0 x1 p0 p1
    rw [e, Nat.shiftRight_eq_div_pow]
    unfold TmOk
    constructor
    · have := Nat.div_le_div_right (c := 268435456) (le_max_left (1073741824 * x1 - p0) (p1 - 1073741824 * x0)); norm_num at *; omega
    · have := Nat.div_le_div_right (c := 268435456) (le_max_right (1073741824 * x1 - p0) (p1 - 1073741824 * x0)); norm_num at *; omega
  · have : m ≤ 2 ^ 60 := by
      rw [← hm]
      cases Nat.ble (Nat.sub p1 (Nat.mul 1073741824 x0)) (Nat.sub (Nat.mul 1073741824 x1) p0)
      · show p1 - 1073741824 * x0 ≤ 2 ^ 60; omega
      · show 1073741824 * x1 - p0 ≤ 2 ^ 60; omega
    have : m >>> 28 ≤ 2 ^ 32 := shr_le (by omega)
    show 1 + m >>> 28 ≤ 2 ^ 34
    omega

/-! ## the least values at the ends of the sides -/

/-- lower bounds of the values at the lower and upper end of the three sides, and of all values -/
structure Vals where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ
  z0 : ℕ
  z1 : ℕ
  m : ℕ

structure EndsOk (v : Bool → Bool → Bool → ℕ) (V : Vals) : Prop where
  x0 : ∀ j k, V.x0 ≤ v false j k
  x1 : ∀ j k, V.x1 ≤ v true j k
  y0 : ∀ i k, V.y0 ≤ v i false k
  y1 : ∀ i k, V.y1 ≤ v i true k
  z0 : ∀ i j, V.z0 ≤ v i j false
  z1 : ∀ i j, V.z1 ≤ v i j true
  m : V.m ≤ V.x0 ∧ V.m ≤ V.x1 ∧ V.m ≤ V.y0 ∧ V.m ≤ V.y1 ∧ V.m ≤ V.z0 ∧ V.m ≤ V.z1
  big : V.x0 ≤ 2 ^ 62 ∧ V.x1 ≤ 2 ^ 62 ∧ V.y0 ≤ 2 ^ 62 ∧ V.y1 ≤ 2 ^ 62 ∧ V.z0 ≤ 2 ^ 62 ∧ V.z1 ≤ 2 ^ 62

theorem ends_lane {v : ℕ → Bool → Bool → Bool → ℕ} (bv : ∀ W ∈ l, ∀ i j k, v W i j k ≤ 2 ^ 62) {k : Rec → Rec → Rec → ℕ → Bool}
    (h : ends (HB * ones l) (pk l fun W => v W false false false) (pk l fun W => v W false false true) (pk l fun W => v W false true false) (pk l fun W => v W false true true)
      (pk l fun W => v W true false false) (pk l fun W => v W true false true) (pk l fun W => v W true true false) (pk l fun W => v W true true true) k = true) :
    ∃ V : ℕ → Vals, (∀ W ∈ l, EndsOk (v W) (V W)) ∧
      k ⟨pk l fun W => (V W).x0, pk l fun W => (V W).x1⟩ ⟨pk l fun W => (V W).y0, pk l fun W => (V W).y1⟩ ⟨pk l fun W => (V W).z0, pk l fun W => (V W).z1⟩ (pk l fun W => (V W).m) = true := by
  have mn {f g : ℕ → ℕ} (hf : ∀ W ∈ l, f W ≤ 2 ^ 62) (hg : ∀ W ∈ l, g W ≤ 2 ^ 62) : mnN (HB * ones l) (pk l f) (pk l g) = pk l fun W => min (f W) (g W) :=
    (mnx_eq (fun W hW => small_HB ((hf W hW).trans (by norm_num))) fun W hW => small_HB ((hg W hW).trans (by norm_num))).1
  have mb {f g : ℕ → ℕ} (hf : ∀ W ∈ l, f W ≤ 2 ^ 62) : ∀ W ∈ l, min (f W) (g W) ≤ 2 ^ 62 := fun W hW => (min_le_left _ _).trans (hf W hW)
  have b (i j k) : ∀ W ∈ l, v W i j k ≤ 2 ^ 62 := fun W hW => bv W hW i j k
  unfold ends at h
  simp only at h
  rw [mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _), mn (b _ _ _) (b _ _ _)] at h
  rw [mn (mb (b _ _ _)) (mb (b _ _ _)), mn (mb (b _ _ _)) (mb (b _ _ _)), mn (mb (b _ _ _)) (mb (b _ _ _)), mn (mb (b _ _ _)) (mb (b _ _ _)), mn (mb (b _ _ _)) (mb (b _ _ _)), mn (mb (b _ _ _)) (mb (b _ _ _))] at h
  rw [mn (mb (mb (b _ _ _))) (mb (mb (b _ _ _)))] at h
  refine ⟨fun W => ⟨_, _, _, _, _, _, _⟩, fun W hW => ?_, h⟩
  have q := bv W hW
  have q0 := q false false false
  have q1 := q false false true
  have q2 := q false true false
  have q3 := q false true true
  have q4 := q true false false
  have q5 := q true false true
  have q6 := q true true false
  have q7 := q true true true
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 6 (rintro (_ | _) (_ | _) <;> simp only [min_le_iff, le_refl, true_or, or_true])
  · simp only [le_min_iff, min_le_iff, le_refl, true_or, or_true, and_self]
  · simp only [min_le_iff, q0, q1, q2, q3, q4, q5, q6, q7, true_or, and_self]

end Lines.TriS

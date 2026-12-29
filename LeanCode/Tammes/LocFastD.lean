import Tammes.LocPass
import Tammes.LocFastK

/-! # The determinant and its inverse square root with natural numbers: soundness -/

noncomputable section
namespace Tammes.Loc.K.Ps
open Real

/-- the scaled number `r` lies between two natural numbers -/
def Nx (a b : ℕ) (r : ℝ) : Prop := (a : ℝ) ≤ r ∧ r ≤ b

theorem u_val : u = 4294967296 := rfl

theorem nsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp; linarith

theorem dN_def (x y z : ℕ) : dN x y z = (79228162514264337593543950336 + 2 * (x * y * z)) - 4294967296 * (x * x + y * y + z * z) := rfl

theorem dN_ge (x y z : ℕ) : dr x y z ≤ dN x y z := by
  rw [dN_def]
  refine le_trans (le_of_eq ?_) (nsub_ge _ _)
  unfold dr; rw [u_val]; push_cast; ring
theorem dN_eq {x y z : ℕ} (h : 0 < dN x y z) : (dN x y z : ℝ) = dr x y z := by
  rw [dN_def] at *
  rw [Nat.cast_sub (by omega)]
  unfold dr; rw [u_val]; push_cast; ring

/-- the values of one variable that count -/
def Ch (o : Bool) (u v X : ℕ) : Prop := X = u ∨ (o = false ∧ X = v)

theorem lsr_eq (a b : ℕ) (k : ℕ → Bool) : lsr a b k = k (min a b) := by
  unfold lsr
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun n => by rw [Nat.ble_eq_true_of_le n] at h; cases h
    rw [min_eq_right (by omega)]
  · rw [min_eq_left (Nat.le_of_ble_eq_true h)]
theorem gtr_eq (a b : ℕ) (k : ℕ → Bool) : gtr a b k = k (max a b) := by
  unfold gtr
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun n => by rw [Nat.ble_eq_true_of_le n] at h; cases h
    rw [max_eq_left (by omega)]
  · rw [max_eq_right (Nat.le_of_ble_eq_true h)]

theorem two_lsr {o : Bool} {u v : ℕ} {f : ℕ → (ℕ → Bool) → Bool} {k : ℕ → Bool} {S : ℕ → ℕ → Prop} (h : two lsr o u v f k = true)
    (hf : ∀ a k, f a k = true → ∃ m, k m = true ∧ S a m) : ∃ m, k m = true ∧ ∀ X, Ch o u v X → ∃ m', S X m' ∧ m ≤ m' := by
  cases o
  · obtain ⟨a, h, sa⟩ := hf _ _ h
    obtain ⟨b, h, sb⟩ := hf _ _ h
    rw [lsr_eq] at h
    refine ⟨_, h, fun X c => ?_⟩
    rcases c with rfl | ⟨-, rfl⟩
    · exact ⟨a, sa, min_le_left _ _⟩
    · exact ⟨b, sb, min_le_right _ _⟩
  · obtain ⟨a, h, sa⟩ := hf _ _ h
    refine ⟨_, h, fun X c => ?_⟩
    rcases c with rfl | ⟨c, -⟩
    · exact ⟨a, sa, le_rfl⟩
    · cases c
theorem two_gtr {o : Bool} {u v : ℕ} {f : ℕ → (ℕ → Bool) → Bool} {k : ℕ → Bool} {S : ℕ → ℕ → Prop} (h : two gtr o u v f k = true)
    (hf : ∀ a k, f a k = true → ∃ m, k m = true ∧ S a m) : ∃ m, k m = true ∧ ∀ X, Ch o u v X → ∃ m', S X m' ∧ m' ≤ m := by
  cases o
  · obtain ⟨a, h, sa⟩ := hf _ _ h
    obtain ⟨b, h, sb⟩ := hf _ _ h
    rw [gtr_eq] at h
    refine ⟨_, h, fun X c => ?_⟩
    rcases c with rfl | ⟨-, rfl⟩
    · exact ⟨a, sa, le_max_left _ _⟩
    · exact ⟨b, sb, le_max_right _ _⟩
  · obtain ⟨a, h, sa⟩ := hf _ _ h
    refine ⟨_, h, fun X c => ?_⟩
    rcases c with rfl | ⟨c, -⟩
    · exact ⟨a, sa, le_rfl⟩
    · cases c

theorem dr_sub (a a' b c : ℝ) : dr a b c - dr a' b c = (a - a') * (2 * (b * c) - u * (a + a')) := by unfold dr; ring

/-- what `md` says about the variable `a` -/
structure Md (a1 a2 b1 b2 c1 c2 : ℕ) (o : Bool) (p v q : ℕ) : Prop where
  pi : p = a1 ∨ p = a2
  vi : v = a1 ∨ v = a2
  mn : ∀ a b c : ℝ, Nx a1 a2 a → Nx b1 b2 b → Nx c1 c2 c → ∃ X : ℕ, Ch o p v X ∧ Nx a1 a2 X ∧ dr X b c ≤ dr a b c
  mx : ∀ a b c : ℝ, Nx a1 a2 a → Nx b1 b2 b → Nx c1 c2 c → ∃ X : ℕ, Ch o v p X ∧ Nx a1 a2 X ∧ dr a b c ≤ dr X b c + u * q / 4

theorem md_sound {a1 a2 b1 b2 c1 c2 : ℕ} {k : Bool → ℕ → ℕ → ℕ → Bool} (h : md a1 a2 b1 b2 c1 c2 k = true) :
    ∃ o p v q, k o p v q = true ∧ Md a1 a2 b1 b2 c1 c2 o p v q := by
  unfold md at h
  have u0 := u_pos
  cases h1 : Nat.ble (Nat.mul b2 c2) (Nat.mul 4294967296 a1)
  · rw [h1] at h
    cases h2 : Nat.ble (Nat.mul 4294967296 a2) (Nat.mul b1 c1)
    · rw [h2] at h
      have h : k false a1 a2 ((a2 - a1) * (a2 - a1)) = true := by
        have h' := h; dsimp only at h'; rw [fc_eq] at h'; exact h'
      refine ⟨_, _, _, _, h, Or.inl rfl, Or.inr rfl, fun a b c ha hb hc => ?_, fun a b c ha hb hc => ?_⟩
      · have le : (a1 : ℝ) ≤ a2 := ha.1.trans ha.2
        by_cases e : dr a1 b c ≤ dr a b c
        · exact ⟨a1, Or.inl rfl, ⟨le_rfl, le⟩, e⟩
        · refine ⟨a2, Or.inr ⟨rfl, rfl⟩, ⟨le, le_rfl⟩, ?_⟩
          push Not at e
          have e1 := dr_sub a a1 b c
          have e2 := dr_sub a a2 b c
          have lt : (a1 : ℝ) < a := by
            rcases ha.1.lt_or_eq with g | g
            · exact g
            · rw [g] at e; exact absurd e (lt_irrefl _)
          have n1 : 2 * (b * c) - u * (a + a1) < 0 := by
            by_contra! n; have := mul_nonneg (sub_nonneg.mpr lt.le) n; linarith
          have n2 : 2 * (b * c) - u * (a + a2) ≤ 0 := by nlinarith
          have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha.2) n2
          linarith
      · have le : (a1 : ℝ) ≤ a2 := ha.1.trans ha.2
        have cq : (((a2 - a1) * (a2 - a1) : ℕ) : ℝ) = ((a2 : ℝ) - a1) * (a2 - a1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by exact_mod_cast le)]
        rw [cq]
        by_cases e : dr a2 b c ≤ dr a1 b c
        · refine ⟨a1, Or.inr ⟨rfl, rfl⟩, ⟨le_rfl, le⟩, ?_⟩
          have e1 := dr_sub a a1 b c
          have e2 := dr_sub a2 a1 b c
          rcases le.lt_or_eq with lt | eq
          · have n : 2 * (b * c) - u * (a2 + a1) ≤ 0 := by
              by_contra! n; have := mul_pos (sub_pos.mpr lt) n; linarith
            have g : (a - a1) * (2 * (b * c) - u * (a + a1)) ≤ (a - a1) * (u * (a2 - a)) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha.1)
            nlinarith [mul_nonneg u0.le (sq_nonneg (2 * a - a1 - a2))]
          · have : a = a1 := le_antisymm (ha.2.trans eq.symm.le) ha.1
            rw [this, eq]; simp
        · refine ⟨a2, Or.inl rfl, ⟨le, le_rfl⟩, ?_⟩
          push Not at e
          have e1 := dr_sub a a2 b c
          have e2 := dr_sub a2 a1 b c
          have lt : (a1 : ℝ) < a2 := by
            rcases le.lt_or_eq with g | g
            · exact g
            · rw [g] at e; exact absurd e (lt_irrefl _)
          have n : 0 ≤ 2 * (b * c) - u * (a2 + a1) := by
            by_contra! n; have := mul_neg_of_pos_of_neg (sub_pos.mpr lt) n; linarith
          have g : (a2 - a) * (u * (a1 - a)) ≤ (a2 - a) * (2 * (b * c) - u * (a + a2)) := mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha.2)
          nlinarith [mul_nonneg u0.le (sq_nonneg (2 * a - a1 - a2))]
    · rw [h2] at h
      have h : k true a1 a2 0 = true := h
      have i := Nat.le_of_ble_eq_true h2
      rw [nmul, nmul] at i
      have i' : u * a2 ≤ (b1 : ℝ) * c1 := by rw [u_val]; exact_mod_cast i
      refine ⟨_, _, _, _, h, Or.inl rfl, Or.inr rfl, fun a b c ha hb hc => ⟨a1, Or.inl rfl, ⟨le_rfl, ha.1.trans ha.2⟩, ?_⟩, fun a b c ha hb hc => ⟨a2, Or.inl rfl, ⟨ha.1.trans ha.2, le_rfl⟩, ?_⟩⟩
      all_goals
        have bc : (b1 : ℝ) * c1 ≤ b * c := mul_le_mul hb.1 hc.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hb.1)
      · have e := dr_sub a a1 b c
        have := mul_nonneg (sub_nonneg.mpr ha.1) (show 0 ≤ 2 * (b * c) - u * (a + a1) by nlinarith [ha.1, ha.2])
        linarith
      · have e := dr_sub a a2 b c
        have := mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 2 * (b * c) - u * (a + a2) by nlinarith [ha.1, ha.2])
        push_cast
        linarith
  · rw [h1] at h
    have h : k true a2 a1 0 = true := h
    have i := Nat.le_of_ble_eq_true h1
    rw [nmul, nmul] at i
    have i' : (b2 : ℝ) * c2 ≤ u * a1 := by rw [u_val]; exact_mod_cast i
    refine ⟨_, _, _, _, h, Or.inr rfl, Or.inl rfl, fun a b c ha hb hc => ⟨a2, Or.inl rfl, ⟨ha.1.trans ha.2, le_rfl⟩, ?_⟩, fun a b c ha hb hc => ⟨a1, Or.inl rfl, ⟨le_rfl, ha.1.trans ha.2⟩, ?_⟩⟩
    all_goals
      have bc : b * c ≤ (b2 : ℝ) * c2 := mul_le_mul hb.2 hc.2 ((Nat.cast_nonneg _).trans hc.1) (Nat.cast_nonneg _)
    · have e := dr_sub a a2 b c
      have := mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ u * (a + a2) - 2 * (b * c) by nlinarith [ha.1, ha.2])
      linarith
    · have e := dr_sub a a1 b c
      have := mul_nonneg (sub_nonneg.mpr ha.1) (show 0 ≤ u * (a + a1) - 2 * (b * c) by nlinarith [ha.1, ha.2])
      push_cast
      linarith

theorem her_eq (d : ℕ) : ∀ (n r : ℕ), ∃ v, ∀ k : ℕ → Bool, her d n r k = k v
  | 0, r => ⟨r, fun _ => rfl⟩
  | n + 1, r => by
    obtain ⟨v, h⟩ := her_eq d n (Nat.div (Nat.add r (Nat.div 340282366920938463463374607431768211456 (Nat.mul d r))) 2)
    exact ⟨v, fun k => by rw [show her d (n + 1) r k = fc (Nat.div (Nat.add r (Nat.div 340282366920938463463374607431768211456 (Nat.mul d r))) 2) fun r => her d n r k from rfl, fc_eq, h]⟩

/-- the upper bound of `t = u / √D`: one Heron step -/
theorem her_up {t : ℝ} {d r : ℕ} (hd : 0 < d) (hr : 0 < r) (h : t ^ 2 * d ≤ 340282366920938463463374607431768211456) :
    t ≤ ((r + 340282366920938463463374607431768211456 / (d * r)) / 2 + 1 : ℕ) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have a1 := Nat.lt_div_mul_add (a := 340282366920938463463374607431768211456) (Nat.mul_pos hd hr)
  generalize 340282366920938463463374607431768211456 / (d * r) = q at *
  have a2 : r + q < (r + q) / 2 * 2 + 2 := by omega
  generalize (r + q) / 2 = s at *
  have a1' : (340282366920938463463374607431768211456 : ℝ) < q * (d * r) + d * r := by exact_mod_cast a1
  have a2' : (r + q + 1 : ℝ) ≤ s * 2 + 2 := by exact_mod_cast a2
  have k : 2 * t * r * d ≤ (r + (q + 1)) * r * d := by nlinarith [mul_nonneg hd'.le (sq_nonneg (t - r))]
  have k2 : 2 * t ≤ r + (q + 1) := le_of_mul_le_mul_right (by linarith [k] : 2 * t * (r * d) ≤ (r + (q + 1)) * (r * d)) (mul_pos hr' hd')
  push_cast
  linarith

/-- the lower bound -/
theorem her_lo {t : ℝ} {d r : ℕ} (t0 : 0 < t) (h : 340282366920938463463374607431768211456 ≤ t ^ 2 * d) :
    ((r * (1020847100762815390390123822295304634368 - d * (r * r)) / 2 ^ 129 : ℕ) : ℝ) ≤ t := by
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  refine le_trans Nat.cast_div_le ?_
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (d * (r * r)) 1020847100762815390390123822295304634368 with g | g
  · rw [Nat.cast_mul, Nat.cast_sub g]
    push_cast
    have t2 : 0 < t ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ t2
    have : (r:ℝ) ^ 3 * 340282366920938463463374607431768211456 ≤ r ^ 3 * (t ^ 2 * d) := mul_le_mul_of_nonneg_left h (by positivity)
    nlinarith [mul_nonneg (sq_nonneg (t - r)) (by positivity : 0 ≤ 2 * t + r)]
  · rw [Nat.sub_eq_zero_of_le g]; simp; positivity

theorem box_lt {a b : ℕ} {r : ℝ} (h : Nx a b (r * u)) (hb : b < 4294967296) : -1 < r ∧ r < 1 := by
  have u0 := u_pos
  have h0 : 0 ≤ r * u := (Nat.cast_nonneg _).trans h.1
  have h1 : r * u < u := h.2.trans_lt (by rw [u_val]; exact_mod_cast hb)
  constructor <;> nlinarith

theorem dF_sound {x1 x2 y1 y2 z1 z2 s r : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : dF x1 x2 y1 y2 z1 z2 s r k = true) :
    ∃ sl sh r', k sl sh r' = true ∧ sl ≤ 68719476736 ∧ sh ≤ 68719476736 ∧ (x2 < 4294967296 ∧ y2 < 4294967296 ∧ z2 < 4294967296) ∧
      ∀ a b c : ℝ, Nx x1 x2 (a * u) → Nx y1 y2 (b * u) → Nx z1 z2 (c * u) → 0 < D a b c ∧ (sl : ℝ) ≤ S a b c * u ∧ S a b c * u ≤ sh := by
  unfold dF at h
  simp only [nd_iff] at h
  obtain ⟨hx, hy, hz, h⟩ := h
  have hx := Nat.blt_eq.mp hx
  have hy := Nat.blt_eq.mp hy
  have hz := Nat.blt_eq.mp hz
  obtain ⟨ox, xu, xv, qx, h, mx⟩ := md_sound h
  obtain ⟨oy, yu, yv, qy, h, my⟩ := md_sound h
  obtain ⟨oz, zu, zv, qz, h, mz⟩ := md_sound h
  obtain ⟨lo, h, hlo⟩ := two_lsr (S := fun X m => ∀ Y, Ch oy yu yv Y → ∃ m', (∀ Z, Ch oz zu zv Z → ∃ m'', m'' = dN X Y Z ∧ m' ≤ m'') ∧ m ≤ m') h fun X k h =>
    two_lsr (S := fun Y m => ∀ Z, Ch oz zu zv Z → ∃ m'', m'' = dN X Y Z ∧ m ≤ m'') h fun Y k h => two_lsr (S := fun Z m => m = dN X Y Z) h fun Z k h => ⟨_, by rw [fc_eq] at h; exact h, rfl⟩
  obtain ⟨hi, h, hhi⟩ := two_gtr (S := fun X m => ∀ Y, Ch oy yv yu Y → ∃ m', (∀ Z, Ch oz zv zu Z → ∃ m'', m'' = dN X Y Z ∧ m'' ≤ m') ∧ m' ≤ m) h fun X k h =>
    two_gtr (S := fun Y m => ∀ Z, Ch oz zv zu Z → ∃ m'', m'' = dN X Y Z ∧ m'' ≤ m) h fun Y k h => two_gtr (S := fun Z m => m = dN X Y Z) h fun Z k h => ⟨_, by rw [fc_eq] at h; exact h, rfl⟩
  simp only [fc_eq, nd_iff] at h
  obtain ⟨d0, h⟩ := h
  have d0 := Nat.blt_eq.mp d0
  obtain ⟨r0, e0⟩ := her_eq (Nat.shiftRight (Nat.add (Nat.shiftRight lo 32) (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 4 hi) (Nat.mul 4294967296 (Nat.add (Nat.add qx qy) qz))) 34) 1)) 1) s r
  rw [e0] at h
  obtain ⟨r1, e1⟩ := her_eq (Nat.shiftRight lo 32) 1 r0
  rw [e1] at h
  obtain ⟨r2, e2⟩ := her_eq (Nat.add (Nat.shiftRight (Nat.add (Nat.mul 4 hi) (Nat.mul 4294967296 (Nat.add (Nat.add qx qy) qz))) 34) 1) 1 r0
  rw [e2] at h
  simp only [nd_iff] at h
  obtain ⟨r10, h1, h2, h⟩ := h
  have r10 := Nat.blt_eq.mp r10
  refine ⟨_, _, _, h, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h1, ⟨hx, hy, hz⟩, fun a b c ha hb hc => ?_⟩
  have u0 := u_pos
  -- the lower bound of the determinant
  obtain ⟨X, cX, nX, iX⟩ := mx.mn _ _ _ ha hb hc
  obtain ⟨Y, cY, nY, iY⟩ := my.mn (b * u) X (c * u) hb nX hc
  obtain ⟨Z, cZ, nZ, iZ⟩ := mz.mn (c * u) X Y hc nX nY
  obtain ⟨m1, a1, b1⟩ := hlo X cX
  obtain ⟨m2, a2, b2⟩ := a1 Y cY
  obtain ⟨m3, rfl, b3⟩ := a2 Z cZ
  have sw1 : dr (b * u) X (c * u) = dr X (b * u) (c * u) := by unfold dr; ring
  have sw2 : dr Y X (c * u) = dr X Y (c * u) := by unfold dr; ring
  have sw3 : dr (c * u) X Y = dr X Y (c * u) := by unfold dr; ring
  have sw4 : dr Z X Y = dr X Y Z := by unfold dr; ring
  have dl : Nat.shiftRight lo 32 = lo / 4294967296 := by show lo >>> 32 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [dl] at d0 ⊢
  have lp : 0 < lo := by omega
  have eq := dN_eq (x := X) (y := Y) (z := Z) (by omega)
  have low : ((lo / 4294967296 : ℕ) : ℝ) * 4294967296 ≤ u ^ 3 * D a b c := by
    have h1 : lo / 4294967296 * 4294967296 ≤ dN X Y Z := by omega
    have h1' : ((lo / 4294967296 : ℕ) : ℝ) * 4294967296 ≤ dN X Y Z := by exact_mod_cast h1
    rw [← dr_eq]; linarith
  -- the upper bound
  obtain ⟨X', cX', nX', iX'⟩ := mx.mx _ _ _ ha hb hc
  obtain ⟨Y', cY', nY', iY'⟩ := my.mx (b * u) X' (c * u) hb nX' hc
  obtain ⟨Z', cZ', nZ', iZ'⟩ := mz.mx (c * u) X' Y' hc nX' nY'
  obtain ⟨n1, p1, q1⟩ := hhi X' cX'
  obtain ⟨n2, p2, q2⟩ := p1 Y' cY'
  obtain ⟨n3, rfl, q3⟩ := p2 Z' cZ'
  have tw1 : dr (b * u) X' (c * u) = dr X' (b * u) (c * u) := by unfold dr; ring
  have tw2 : dr Y' X' (c * u) = dr X' Y' (c * u) := by unfold dr; ring
  have tw3 : dr (c * u) X' Y' = dr X' Y' (c * u) := by unfold dr; ring
  have tw4 : dr Z' X' Y' = dr X' Y' Z' := by unfold dr; ring
  have ge := dN_ge X' Y' Z'
  have dh : Nat.shiftRight (Nat.add (Nat.mul 4 hi) (Nat.mul 4294967296 (Nat.add (Nat.add qx qy) qz))) 34 = (4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 := by
    show (4 * hi + 4294967296 * (qx + qy + qz)) >>> 34 = _; rw [Nat.shiftRight_eq_div_pow]
  rw [dh]
  have upp : u ^ 3 * D a b c ≤ (((4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 + 1 : ℕ) : ℝ) * 4294967296 := by
    have h1 : 4 * dN X' Y' Z' + 4294967296 * (qx + qy + qz) ≤ ((4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 + 1) * 17179869184 := by omega
    have h1' : (4 * dN X' Y' Z' + 4294967296 * (qx + qy + qz) : ℝ) ≤ (((4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 + 1 : ℕ) : ℝ) * 17179869184 := by exact_mod_cast h1
    rw [← dr_eq]
    rw [u_val] at iX' iY' iZ' ⊢
    rw [u_val] at tw1 tw2 tw3
    linarith
  generalize lo / 4294967296 = L at d0 low ⊢
  have eH : Nat.add ((4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184) 1 = (4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 + 1 := rfl
  rw [eH]
  generalize (4 * hi + 4294967296 * (qx + qy + qz)) / 17179869184 + 1 = U at upp ⊢
  have L0 : (0:ℝ) < L := by exact_mod_cast d0
  have D0 : 0 < D a b c := by
    by_contra! n
    nlinarith [mul_nonneg (pow_pos u0 3).le (neg_nonneg.mpr n)]
  have s0 := S_pos D0
  have s2 := S_sq D0
  have t0 : 0 < S a b c * u := mul_pos s0 u0
  have key : (S a b c * u) ^ 2 * (u ^ 3 * D a b c) = u ^ 5 := by linear_combination u ^ 5 * s2
  have t2 : 0 < (S a b c * u) ^ 2 := by positivity
  refine ⟨D0, ?_, ?_⟩
  · have e : (Nat.shiftRight (Nat.mul r2 (Nat.sub 1020847100762815390390123822295304634368 (Nat.mul U (Nat.mul r2 r2)))) 129)
        = r2 * (1020847100762815390390123822295304634368 - U * (r2 * r2)) / 2 ^ 129 := by
      show (r2 * (1020847100762815390390123822295304634368 - U * (r2 * r2))) >>> 129 = _; rw [Nat.shiftRight_eq_div_pow]
    rw [e]
    refine her_lo t0 ?_
    have := mul_le_mul_of_nonneg_left upp t2.le
    rw [key, u_val] at this
    rw [u_val]
    refine le_of_mul_le_mul_right (a := 4294967296) (le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))) (by norm_num)
    norm_num
  · refine her_up d0 r10 ?_
    have := mul_le_mul_of_nonneg_left low t2.le
    rw [key, u_val] at this
    rw [u_val]
    refine le_of_mul_le_mul_right (a := 4294967296) (le_trans (le_of_eq (by ring)) (this.trans (le_of_eq ?_))) (by norm_num)
    norm_num

end Tammes.Loc.K.Ps
#print axioms Tammes.Loc.K.Ps.dF_sound

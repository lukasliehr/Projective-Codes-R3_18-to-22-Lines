import Lines.TriOne
import Lines.TriLocal

/-! # One corner of a triangle: the program `corner`

`CornOk p q r s a b c ...`: what the numbers of the program mean: `s` the square root of `2^120 D`, `a b c` the three angles (units `2^-32`, error 80), nine values of the polynomials plus 1 (units `2^-32`, error 16).
`corner_sound`: if `corner` returns true, such numbers exist, and the program goes on with their combinations `lin3`. No lanes here. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Real Set

/-- `N` is `v` in units `2^-32`, rounded down -/
def Fl (N : ℕ) (v : ℝ) : Prop := (N : ℝ) ≤ v * 4294967296 ∧ v * 4294967296 ≤ N + 1

theorem mul_near {a a' b b' ea eb : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ 1) (h1 : |a' - a| ≤ ea) (h2 : |b' - b| ≤ eb) : |a' * b' - a * b| ≤ ea + eb := by
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact (mul_le_mul h1 hb (abs_nonneg _) ((abs_nonneg _).trans h1)).trans (mul_one _).le
  · rw [abs_mul]; exact (mul_le_mul ha h2 (abs_nonneg _) zero_le_one).trans (one_mul _).le

theorem Fl.near {N : ℕ} {v : ℝ} (h : Fl N v) : |(N : ℝ) / 4294967296 - v| ≤ 1 / 4294967296 := by
  obtain ⟨a, b⟩ := h
  rw [abs_le]
  constructor
  · have : v ≤ (N + 1) / 4294967296 := by rw [le_div_iff₀ (by norm_num)]; exact b
    rw [add_div] at this; linarith
  · have : (N : ℝ) / 4294967296 ≤ v := by rw [div_le_iff₀ (by norm_num)]; exact a
    linarith

theorem scal_lo {m v c B : ℝ} (m0 : 0 ≤ m) (mc : m ≤ c) (hv : -B ≤ v) (B0 : 0 ≤ B) : -(c * B) ≤ m * v := by
  have a := mul_le_mul_of_nonneg_left hv m0
  have b := mul_le_mul_of_nonneg_right mc B0
  linarith

theorem two_lo {t u : ℝ} (t0 : -(3 / 10) ≤ t) (t1 : t ≤ 2 / 3) (u0 : -(3 / 10) ≤ u) (u1 : u ≤ 2 / 3) : -(1 / 5) ≤ t * u := by
  rcases le_total 0 t with a | a
  · have := scal_lo (B := 3 / 10) a t1 u0 (by norm_num); linarith
  · have := scal_lo (m := -t) (v := -u) (c := 3 / 10) (B := 2 / 3) (by linarith) (by linarith) (by linarith) (by norm_num); linarith

theorem shr_bd (a n : ℕ) : ((Nat.shiftRight a n : ℕ) : ℝ) * 2 ^ n ≤ a ∧ (a : ℝ) ≤ (((Nat.shiftRight a n : ℕ) : ℝ) + 1) * 2 ^ n := by
  have e : Nat.shiftRight a n = a / 2 ^ n := Nat.shiftRight_eq_div_pow a n
  rw [e]
  have h1 := Nat.div_mul_le_self a (2 ^ n)
  have h2 : a < (a / 2 ^ n + 1) * 2 ^ n := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2.le

/-- the polynomial of the opposite angle -/
theorem qa_sound {X M : ℕ} {t m : ℝ} (hX : Fl X (t + 1)) (hM : Fl M m) (t1 : |t| ≤ 9 / 10) (m0 : 0 ≤ m) (m1 : m ≤ 3 / 4) {k : ℕ → Bool} (h : qa X M k = true) :
    ∃ a : ℕ, |(a : ℝ) - (1 + -(t * m ^ 2)) * 4294967296| ≤ 16 ∧ k a = true := by
  refine ⟨_, ?_, h⟩
  have sh := shr_bd (Nat.sub (Nat.add 79228162514264337593543950336 (Nat.mul 4294967296 (Nat.mul M M))) (Nat.mul X (Nat.mul M M))) 64
  obtain ⟨t2, t3⟩ := abs_le.mp t1
  have X2 : X ≤ 2 * 4294967296 := by have : (X : ℝ) ≤ 2 * 4294967296 := by linarith [hX.1]
                                     exact_mod_cast this
  have M2 : M ≤ 4294967296 := by have : (M : ℝ) ≤ 4294967296 := by linarith [hM.1]
                                 exact_mod_cast this
  have le : X * (M * M) ≤ 79228162514264337593543950336 + 4294967296 * (M * M) := by
    have a : M * M ≤ 4294967296 * 4294967296 := Nat.mul_le_mul M2 M2
    have b := Nat.mul_le_mul_right (M * M) X2
    omega
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at sh ⊢
  rw [Nat.cast_sub le] at sh
  push_cast at sh
  generalize ((Nat.shiftRight (79228162514264337593543950336 + 4294967296 * (M * M) - X * (M * M)) 64 : ℕ) : ℝ) = a at *
  have nX := hX.near
  have nM := hM.near
  set X' := (X : ℝ) / 4294967296 with hX'
  set M' := (M : ℝ) / 4294967296 with hM'
  have eX : (X : ℝ) = X' * 4294967296 := by rw [hX']; ring
  have eM : (M : ℝ) = M' * 4294967296 := by rw [hM']; ring
  rw [eX, eM] at sh
  have aM : |M'| ≤ 1 := by obtain ⟨u, v⟩ := abs_le.mp nM; rw [abs_le]; constructor <;> linarith
  have am : |m| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have n1 := mul_near am aM nM nM
  have aMM : |M' * M'| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ aM (abs_nonneg _) aM
  have nX' : |X' - 1 - t| ≤ 1 / 4294967296 := by rw [show X' - 1 - t = X' - (t + 1) by ring]; exact nX
  have n2 := mul_near (a := t) (a' := X' - 1) (by linarith) aMM nX' n1
  obtain ⟨u, v⟩ := abs_le.mp n2
  have key : (79228162514264337593543950336 + 4294967296 * (M' * 4294967296 * (M' * 4294967296)) - X' * 4294967296 * (M' * 4294967296 * (M' * 4294967296)) : ℝ) =
      (1 - (X' - 1) * (M' * M')) * 4294967296 * 2 ^ 64 := by ring
  rw [key] at sh
  have s1 := le_of_mul_le_mul_right sh.1 (by positivity)
  have s2 := le_of_mul_le_mul_right sh.2 (by positivity)
  rw [show t * m ^ 2 = t * (m * m) by ring, abs_le]
  constructor <;> linarith

/-- the polynomial of another angle: `Qb x y z = m t1 t2 + d (2 x t2 - z m)`; `Dx = D (4 x)`, `Dz = D (4 z)` in integers -/
theorem qc_sound {X Y M E x z P S Dx Dz : ℕ} {t1 t2 m d : ℝ} (hX : Fl X (t1 + 1)) (hY : Fl Y (t2 + 1)) (hM : Fl M m) (hE : Fl E d) (h1 : -(3 / 10) ≤ t1 ∧ t1 ≤ 2 / 3) (h2 : -(3 / 10) ≤ t2 ∧ t2 ≤ 2 / 3) (m0 : 0 ≤ m) (m1 : m ≤ 3 / 4)
    (d0 : 0 ≤ d) (d1 : d ≤ 9 / 16) (hx : x ≤ 1073741824) (hz : z ≤ 1073741824) (hP : P = X * Y + 18446744073709551616) (hS : S = 4294967296 * (X + Y)) (hDx : Dx = E * (4 * x)) (hDz : Dz = E * (4 * z))
    {k : ℕ → Bool} (h : qc Y M P S Dx Dz k = true) :
    ∃ a : ℕ, |(a : ℝ) - (1 + (m * t1 * t2 + d * (2 * (x / 1073741824) * t2 - z / 1073741824 * m))) * 4294967296| ≤ 16 ∧ k a = true := by
  subst hP hS hDx hDz
  refine ⟨_, ?_, h⟩
  have sh := shr_bd (Nat.sub (Nat.add (Nat.add 79228162514264337593543950336 (Nat.mul M (Nat.add (Nat.mul X Y) 18446744073709551616))) (Nat.mul (Nat.mul 2 (Nat.mul E (Nat.mul 4 x))) Y))
    (Nat.add (Nat.mul M (Nat.add (Nat.mul 4294967296 (Nat.add X Y)) (Nat.mul E (Nat.mul 4 z)))) (Nat.mul 8589934592 (Nat.mul E (Nat.mul 4 x))))) 64
  obtain ⟨a1, a2⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  have at1 : |t1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have at2 : |t2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have nX := hX.near
  have nY := hY.near
  have nM := hM.near
  have nE := hE.near
  set X' := (X : ℝ) / 4294967296 with hX'
  set Y' := (Y : ℝ) / 4294967296 with hY'
  set M' := (M : ℝ) / 4294967296 with hM'
  set E' := (E : ℝ) / 4294967296 with hE'
  set x' := (x : ℝ) / 1073741824 with hx'
  set z' := (z : ℝ) / 1073741824 with hz'
  have eX : (X : ℝ) = X' * 4294967296 := by rw [hX']; ring
  have eY : (Y : ℝ) = Y' * 4294967296 := by rw [hY']; ring
  have eM : (M : ℝ) = M' * 4294967296 := by rw [hM']; ring
  have eE : (E : ℝ) = E' * 4294967296 := by rw [hE']; ring
  have ex : (x : ℝ) = x' * 1073741824 := by rw [hx']; ring
  have ez : (z : ℝ) = z' * 1073741824 := by rw [hz']; ring
  have x0 : 0 ≤ x' := by positivity
  have z0 : 0 ≤ z' := by positivity
  have x1 : x' ≤ 1 := by rw [hx', div_le_one (by norm_num)]; exact_mod_cast hx
  have z1 : z' ≤ 1 := by rw [hz', div_le_one (by norm_num)]; exact_mod_cast hz
  have M0 : 0 ≤ M' := by positivity
  have E0 : 0 ≤ E' := by positivity
  have M1 : M' ≤ 1 := by have := (abs_le.mp nM).2; linarith
  have E1 : E' ≤ 1 := by rw [hE', div_le_one (by norm_num)]; linarith [hE.1]
  have aM : |M'| ≤ 1 := by rw [abs_of_nonneg M0]; exact M1
  have am : |m| ≤ 1 := by rw [abs_of_nonneg m0]; linarith
  have ad : |d| ≤ 1 := by rw [abs_of_nonneg d0]; linarith
  have aX : |X' - 1| ≤ 1 := by obtain ⟨u, v⟩ := abs_le.mp nX; rw [abs_le]; constructor <;> linarith
  have aY : |Y' - 1| ≤ 1 := by obtain ⟨u, v⟩ := abs_le.mp nY; rw [abs_le]; constructor <;> linarith
  have nX' : |X' - 1 - t1| ≤ 1 / 4294967296 := by rw [show X' - 1 - t1 = X' - (t1 + 1) by ring]; exact nX
  have nY' : |Y' - 1 - t2| ≤ 1 / 4294967296 := by rw [show Y' - 1 - t2 = Y' - (t2 + 1) by ring]; exact nY
  -- the three products
  have p1 := mul_near am aX nM nX'
  have amt : |m * t1| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ am (abs_nonneg _) at1
  have p2 := mul_near amt aY p1 nY'
  have q1 := mul_near ad aY nE nY'
  have q2 := mul_near (a := d * t2) (a' := E' * (Y' - 1)) (b := x') (b' := x') (by rw [abs_mul]; exact mul_le_one₀ ad (abs_nonneg _) at2) (by rw [abs_of_nonneg x0]; exact x1) q1 (eb := 0) (by simp)
  have r1 := mul_near ad aM nE nM
  have r2 := mul_near (a := d * m) (a' := E' * M') (b := z') (b' := z') (by rw [abs_mul]; exact mul_le_one₀ ad (abs_nonneg _) am) (by rw [abs_of_nonneg z0]; exact z1) r1 (eb := 0) (by simp)
  obtain ⟨u1, v1⟩ := abs_le.mp p2
  obtain ⟨u2, v2⟩ := abs_le.mp q2
  obtain ⟨u3, v3⟩ := abs_le.mp r2
  -- the exact number before the shift
  have key : (79228162514264337593543950336 + (M : ℝ) * (X * Y + 18446744073709551616) + 2 * (E * (4 * x)) * Y) - (M * (4294967296 * (X + Y) + E * (4 * z)) + 8589934592 * (E * (4 * x))) =
      (1 + (M' * (X' - 1) * (Y' - 1) + (2 * (E' * (Y' - 1) * x') - E' * M' * z'))) * 4294967296 * 2 ^ 64 := by rw [eX, eY, eM, eE, ex, ez]; ring
  have pos : 0 ≤ (1 + (M' * (X' - 1) * (Y' - 1) + (2 * (E' * (Y' - 1) * x') - E' * M' * z'))) * 4294967296 * 2 ^ 64 → (M * (4294967296 * (X + Y) + E * (4 * z)) + 8589934592 * (E * (4 * x))) ≤
      (79228162514264337593543950336 + M * (X * Y + 18446744073709551616) + 2 * (E * (4 * x)) * Y) := fun q => by
    rw [← key] at q
    have : ((M * (4294967296 * (X + Y) + E * (4 * z)) + 8589934592 * (E * (4 * x)) : ℕ) : ℝ) ≤ ((79228162514264337593543950336 + M * (X * Y + 18446744073709551616) + 2 * (E * (4 * x)) * Y : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  have target : m * t1 * t2 + d * (2 * x' * t2 - z' * m) = m * t1 * t2 + (2 * (d * t2 * x') - d * m * z') := by ring
  rw [target]
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at sh ⊢
  rcases le_total 0 ((1 + (M' * (X' - 1) * (Y' - 1) + (2 * (E' * (Y' - 1) * x') - E' * M' * z'))) * 4294967296 * 2 ^ 64) with q | q
  · rw [Nat.cast_sub (pos q)] at sh
    push_cast at sh
    rw [key] at sh
    have s1 := le_of_mul_le_mul_right sh.1 (by positivity)
    have s2 := le_of_mul_le_mul_right sh.2 (by positivity)
    rw [abs_le]
    constructor <;> linarith
  · -- the value plus 1 is positive
    exfalso
    have g0 : -(1 / 5) ≤ t1 * t2 := two_lo (by linarith) (by linarith) (by linarith) (by linarith)
    have g1 : -(3 / 20) ≤ m * t1 * t2 := by have := scal_lo (B := 1 / 5) m0 m1 g0 (by norm_num); rw [mul_assoc]; linarith
    have g2 : -(27 / 160) ≤ d * t2 := by have := scal_lo (B := 3 / 10) (v := t2) d0 d1 (by linarith) (by norm_num); linarith
    have g3 : -(27 / 160) ≤ d * t2 * x' := by have := scal_lo (B := 27 / 160) x0 x1 g2 (by norm_num); rw [mul_comm]; linarith
    have g4 : d * m * z' ≤ 27 / 64 := by
      calc d * m * z' ≤ 9 / 16 * (3 / 4) * 1 := mul_le_mul (mul_le_mul d1 m1 m0 (by norm_num)) z1 z0 (by norm_num)
        _ = 27 / 64 := by norm_num
    have : 0 < (1 + (M' * (X' - 1) * (Y' - 1) + (2 * (E' * (Y' - 1) * x') - E' * M' * z'))) * 4294967296 * 2 ^ 64 := by
      refine mul_pos (mul_pos ?_ (by norm_num)) (by positivity)
      linarith
    exact absurd q (not_le.mpr this)

/-- **what the numbers of one corner mean**; `p q r`: the products of the sides opposite to `a b c` -/
structure CornOk (p q r : ℝ) (s a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ) : Prop where
  D : 0 < D p r q
  s0 : 0 < s
  s1 : (s : ℝ) ^ 2 ≤ Tammes.Loc.D p r q * 1152921504606846976 ^ 2 * (1 + 1 / 1073741824)
  s2 : Tammes.Loc.D p r q * 1152921504606846976 ^ 2 ≤ (s : ℝ) ^ 2 * (1 + 1 / 1073741824)
  a : |(a : ℝ) - angle p q r * 4294967296| ≤ 80
  b : |(b : ℝ) - angle q p r * 4294967296| ≤ 80
  c : |(c : ℝ) - angle r p q * 4294967296| ≤ 80
  a1 : |(a1 : ℝ) - (1 + Qa p r q) * 4294967296| ≤ 16
  b1 : |(b1 : ℝ) - (1 + Qb p r q) * 4294967296| ≤ 16
  c1 : |(c1 : ℝ) - (1 + Qb p q r) * 4294967296| ≤ 16
  b2 : |(b2 : ℝ) - (1 + Qa q p r) * 4294967296| ≤ 16
  c2 : |(c2 : ℝ) - (1 + Qb q p r) * 4294967296| ≤ 16
  a2 : |(a2 : ℝ) - (1 + Qb q r p) * 4294967296| ≤ 16
  c3 : |(c3 : ℝ) - (1 + Qa r q p) * 4294967296| ≤ 16
  a3 : |(a3 : ℝ) - (1 + Qb r q p) * 4294967296| ≤ 16
  b3 : |(b3 : ℝ) - (1 + Qb r p q) * 4294967296| ≤ 16

/-- `t = x - y z` plus 1 in units `2^-60`, and its first digits -/
theorem dir_num {x y z : ℕ} (hx : x ≤ 1073741824) (hy : y ≤ 1073741824) (hz : z ≤ 1073741824) :
    ((Nat.sub (Nat.add (Nat.mul 1073741824 x) 1152921504606846976) (Nat.mul y z) : ℕ) : ℝ) = ((x / 1073741824 : ℝ) - y / 1073741824 * (z / 1073741824)) * 1152921504606846976 + 1152921504606846976 := by
  have le : y * z ≤ 1073741824 * x + 1152921504606846976 := by
    have := Nat.mul_le_mul hy hz
    omega
  simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  rw [Nat.cast_sub le]; push_cast; ring

theorem Fl.of_shr {N : ℕ} {v : ℝ} (h : (N : ℝ) = v * 1152921504606846976) : Fl (Nat.shiftRight N 28) v := by
  have s := shr_bd N 28
  rw [h] at s
  constructor
  · have := s.1; norm_num at this; linarith
  · have := s.2; norm_num at this; linarith

theorem Dswap (p q r : ℝ) : Tammes.Loc.D p r q = Tammes.Loc.D p q r := by unfold Tammes.Loc.D; ring

/-- the nine values of the polynomials -/
theorem cor4_sound {e : Env} {x y z X Y Z mx my mz E P1 S1 P2 S2 P3 S3 Dx Dy Dz Ma Mb Mc : ℕ} {p q r : ℝ} (hp : p = x / 1073741824) (hq : q = y / 1073741824) (hr : r = z / 1073741824)
    (p1 : 1 / 2 ≤ p ∧ p ≤ 7 / 8) (q1 : 1 / 2 ≤ q ∧ q ≤ 7 / 8) (r1 : 1 / 2 ≤ r ∧ r ≤ 7 / 8) (d0 : 0 < Tammes.Loc.D p r q)
    (hX : Fl X (p - q * r + 1)) (hY : Fl Y (q - p * r + 1)) (hZ : Fl Z (r - p * q + 1)) (m1 : Fl mx (1 - p ^ 2)) (m2 : Fl my (1 - q ^ 2)) (m3 : Fl mz (1 - r ^ 2)) (hE : Fl E (Tammes.Loc.D p r q))
    (hP1 : P1 = X * Y + 18446744073709551616) (hS1 : S1 = 4294967296 * (X + Y)) (hP2 : P2 = X * Z + 18446744073709551616) (hS2 : S2 = 4294967296 * (X + Z))
    (hP3 : P3 = Y * Z + 18446744073709551616) (hS3 : S3 = 4294967296 * (Y + Z)) (hDx : Dx = E * (4 * x)) (hDy : Dy = E * (4 * y)) (hDz : Dz = E * (4 * z))
    {k : ℕ → ℕ → ℕ → Bool} (h : cor4 e X Y Z mx my mz P1 S1 P2 S2 P3 S3 Dx Dy Dz Ma Mb Mc k = true) :
    ∃ a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ, (|(a1 : ℝ) - (1 + Qa p r q) * 4294967296| ≤ 16 ∧ |(b1 : ℝ) - (1 + Qb p r q) * 4294967296| ≤ 16 ∧ |(c1 : ℝ) - (1 + Qb p q r) * 4294967296| ≤ 16) ∧
      (|(b2 : ℝ) - (1 + Qa q p r) * 4294967296| ≤ 16 ∧ |(c2 : ℝ) - (1 + Qb q p r) * 4294967296| ≤ 16 ∧ |(a2 : ℝ) - (1 + Qb q r p) * 4294967296| ≤ 16) ∧
      (|(c3 : ℝ) - (1 + Qa r q p) * 4294967296| ≤ 16 ∧ |(a3 : ℝ) - (1 + Qb r q p) * 4294967296| ≤ 16 ∧ |(b3 : ℝ) - (1 + Qb r p q) * 4294967296| ≤ 16) ∧
      k (mxN e.H Ma (lin3 e a1 b1 c1)) (mxN e.H Mb (lin3 e a2 b2 c2)) (mxN e.H Mc (lin3 e a3 b3 c3)) = true := by
  have nx : x ≤ 1073741824 := by
    have : (x : ℝ) ≤ 1073741824 := by have := p1.2; rw [hp, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have ny : y ≤ 1073741824 := by
    have : (y : ℝ) ≤ 1073741824 := by have := q1.2; rw [hq, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have nz : z ≤ 1073741824 := by
    have : (z : ℝ) ≤ 1073741824 := by have := r1.2; rw [hr, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have rng {a b c : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 7 / 8) (hb : 1 / 2 ≤ b ∧ b ≤ 7 / 8) (hc : 1 / 2 ≤ c ∧ c ≤ 7 / 8) : -(3 / 10) ≤ a - b * c ∧ a - b * c ≤ 2 / 3 := by constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
  have tx := rng p1 q1 r1
  have ty := rng q1 p1 r1
  have tz := rng r1 p1 q1
  have ab {t : ℝ} (h : -(3 / 10) ≤ t ∧ t ≤ 2 / 3) : |t| ≤ 9 / 10 := by rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have mr {a : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 7 / 8) : 0 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 3 / 4 := by constructor <;> nlinarith [ha.1, ha.2]
  have d1 : Tammes.Loc.D p r q ≤ 9 / 16 := by
    have : Tammes.Loc.D p r q = (1 - q ^ 2) * (1 - r ^ 2) - (p - q * r) ^ 2 := by unfold Tammes.Loc.D; ring
    rw [this]
    have := mul_le_mul (mr q1).2 (mr r1).2 (mr r1).1 (by norm_num)
    nlinarith [sq_nonneg (p - q * r)]
  unfold cor4 at h
  obtain ⟨a1, ea1, h⟩ := qa_sound hX m1 (ab tx) (mr p1).1 (mr p1).2 h
  obtain ⟨b1, eb1, h⟩ := qc_sound hX hZ m1 hE tx tz (mr p1).1 (mr p1).2 d0.le d1 nx ny hP2 hS2 hDx hDy h
  obtain ⟨c1, ec1, h⟩ := qc_sound hX hY m1 hE tx ty (mr p1).1 (mr p1).2 d0.le d1 nx nz hP1 hS1 hDx hDz h
  obtain ⟨b2, eb2, h⟩ := qa_sound hY m2 (ab ty) (mr q1).1 (mr q1).2 h
  obtain ⟨c2, ec2, h⟩ := qc_sound hY hX m2 hE ty tx (mr q1).1 (mr q1).2 d0.le d1 ny nz (hP1.trans (by ring)) (hS1.trans (by ring)) hDy hDz h
  obtain ⟨a2, ea2, h⟩ := qc_sound hY hZ m2 hE ty tz (mr q1).1 (mr q1).2 d0.le d1 ny nx hP3 hS3 hDy hDx h
  obtain ⟨c3, ec3, h⟩ := qa_sound hZ m3 (ab tz) (mr r1).1 (mr r1).2 h
  obtain ⟨a3, ea3, h⟩ := qc_sound hZ hY m3 hE tz ty (mr r1).1 (mr r1).2 d0.le d1 nz nx (hP3.trans (by ring)) (hS3.trans (by ring)) hDz hDx h
  obtain ⟨b3, eb3, h⟩ := qc_sound hZ hX m3 hE tz tx (mr r1).1 (mr r1).2 d0.le d1 nz ny (hP2.trans (by ring)) (hS2.trans (by ring)) hDz hDy h
  refine ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, h⟩
  · rwa [show Qa p r q = -((p - q * r) * (1 - p ^ 2) ^ 2) by unfold Qa; ring]
  · rwa [show Qb p r q = (1 - p ^ 2) * (p - q * r) * (r - p * q) + Tammes.Loc.D p r q * (2 * (x / 1073741824) * (r - p * q) - y / 1073741824 * (1 - p ^ 2)) by rw [← hp, ← hq]; unfold Qb Tammes.Loc.D; ring]
  · rwa [show Qb p q r = (1 - p ^ 2) * (p - q * r) * (q - p * r) + Tammes.Loc.D p r q * (2 * (x / 1073741824) * (q - p * r) - z / 1073741824 * (1 - p ^ 2)) by rw [← hp, ← hr]; unfold Qb Tammes.Loc.D; ring]
  · rwa [show Qa q p r = -((q - p * r) * (1 - q ^ 2) ^ 2) by unfold Qa; ring]
  · rwa [show Qb q p r = (1 - q ^ 2) * (q - p * r) * (p - q * r) + Tammes.Loc.D p r q * (2 * (y / 1073741824) * (p - q * r) - z / 1073741824 * (1 - q ^ 2)) by rw [← hq, ← hr]; unfold Qb Tammes.Loc.D; ring]
  · rwa [show Qb q r p = (1 - q ^ 2) * (q - p * r) * (r - p * q) + Tammes.Loc.D p r q * (2 * (y / 1073741824) * (r - p * q) - x / 1073741824 * (1 - q ^ 2)) by rw [← hq, ← hp]; unfold Qb Tammes.Loc.D; ring]
  · rwa [show Qa r q p = -((r - p * q) * (1 - r ^ 2) ^ 2) by unfold Qa; ring]
  · rwa [show Qb r q p = (1 - r ^ 2) * (r - p * q) * (q - p * r) + Tammes.Loc.D p r q * (2 * (z / 1073741824) * (q - p * r) - x / 1073741824 * (1 - r ^ 2)) by rw [← hr, ← hp]; unfold Qb Tammes.Loc.D; ring]
  · rwa [show Qb r p q = (1 - r ^ 2) * (r - p * q) * (p - q * r) + Tammes.Loc.D p r q * (2 * (z / 1073741824) * (p - q * r) - y / 1073741824 * (1 - r ^ 2)) by rw [← hr, ← hq]; unfold Qb Tammes.Loc.D; ring]

theorem mnS_eq (a b : ℕ) : mnS a b = min a b := by
  unfold mnS
  cases q : Nat.ble a b with
  | true => exact (Nat.min_eq_left (Nat.ble_eq.mp q)).symm
  | false =>
    have n : ¬ a ≤ b := fun l => by rw [Nat.ble_eq.mpr l] at q; cases q
    have t : b ≤ a := by omega
    exact (Nat.min_eq_right t).symm

/-- **One corner of the box.** `x y z`: the products, units `2^-30`, between `1/2` and `7/8` -/
theorem corner_sound {e : Env} {ja jb jc : ℕ} (ra : RfOk e.ra ja) (rb : RfOk e.rb jb) (rc : RfOk e.rc jc) {x y z g s sm Ma Mb Mc : ℕ} {p q r : ℝ}
    (hp : p = x / 1073741824) (hq : q = y / 1073741824) (hr : r = z / 1073741824) (p1 : 1 / 2 ≤ p ∧ p ≤ 7 / 8) (q1 : 1 / 2 ≤ q ∧ q ≤ 7 / 8) (r1 : 1 / 2 ≤ r ∧ r ≤ 7 / 8)
    {k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (h : corner e x y z (x * x) (y * y) (z * z) g s sm Ma Mb Mc k = true) :
    ∃ s' a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 : ℕ, CornOk p q r s' a b c a1 b1 c1 a2 b2 c2 a3 b3 c3 ∧
      k (lin3 e a b c + g) s' (min s' sm) (mxN e.H Ma (lin3 e a1 b1 c1)) (mxN e.H Mb (lin3 e a2 b2 c2)) (mxN e.H Mc (lin3 e a3 b3 c3)) = true := by
  have nx : x ≤ 1073741824 := by
    have : (x : ℝ) ≤ 1073741824 := by have := p1.2; rw [hp, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have ny : y ≤ 1073741824 := by
    have : (y : ℝ) ≤ 1073741824 := by have := q1.2; rw [hq, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have nz : z ≤ 1073741824 := by
    have : (z : ℝ) ≤ 1073741824 := by have := r1.2; rw [hr, div_le_iff₀ (by norm_num)] at this; linarith
    exact_mod_cast this
  have ex : (x : ℝ) = p * 1073741824 := by rw [hp]; ring
  have ey : (y : ℝ) = q * 1073741824 := by rw [hq]; ring
  have ez : (z : ℝ) = r * 1073741824 := by rw [hr]; ring
  unfold corner at h
  simp only [nd_true, Nat.blt_eq] at h
  obtain ⟨D0, h⟩ := h
  set Dn := Nat.sub (Nat.add 1237940039285380274899124224 (Nat.mul (Nat.mul 2 x) (Nat.mul y z))) (Nat.mul 1073741824 (Nat.add (Nat.add (x * x) (y * y)) (z * z))) with hDn
  have cD : (Dn : ℝ) = Tammes.Loc.D p r q * 1237940039285380274899124224 := by
    have le : 1073741824 * (x * x + y * y + z * z) ≤ 1237940039285380274899124224 + 2 * x * (y * z) := by
      simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] at hDn; omega
    rw [hDn]
    simp only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
    rw [Nat.cast_sub le]; push_cast
    rw [ex, ey, ez]; unfold Tammes.Loc.D; ring
  have dp : 0 < Tammes.Loc.D p r q := by
    have : (0:ℝ) < Dn := by exact_mod_cast D0
    rw [cD] at this; exact pos_of_mul_pos_left this (by norm_num)
  have mr {a : ℝ} (ha : 1 / 2 ≤ a ∧ a ≤ 7 / 8) : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have g1 : Good p q r := ⟨by rw [← Dswap]; exact dp, mr p1, mr q1, mr r1⟩
  have dq : Tammes.Loc.D q p r = Tammes.Loc.D p r q := by unfold Tammes.Loc.D; ring
  have dr : Tammes.Loc.D r p q = Tammes.Loc.D p r q := by unfold Tammes.Loc.D; ring
  have g2 : Good q p r := ⟨by rw [dq]; exact dp, mr q1, mr p1, mr r1⟩
  have g3 : Good r p q := ⟨by rw [dr]; exact dp, mr r1, mr p1, mr q1⟩
  obtain ⟨s', s0, s1, s2, h⟩ := rt_sound (d := Nat.mul 1073741824 Dn) (Nat.mul_pos (by norm_num) D0) h
  have cd : ((Nat.mul 1073741824 Dn : ℕ) : ℝ) = Tammes.Loc.D p r q * 1152921504606846976 ^ 2 := by simp only [Nat.mul_eq]; push_cast; rw [cD]; ring
  rw [cd] at s1 s2
  have TX := dir_num nx ny nz
  have TY := dir_num ny nx nz
  have TZ := dir_num nz nx ny
  rw [← hp, ← hq, ← hr] at TX TY TZ
  unfold cor2 at h
  obtain ⟨a, ea, h⟩ := ang_sound ra g1 s0 TX (by rw [← Dswap]; exact s1) (by rw [← Dswap]; exact s2) h
  obtain ⟨b, eb, h⟩ := ang_sound rb g2 s0 TY (by rw [dq]; exact s1) (by rw [dq]; exact s2) h
  obtain ⟨c, ec, h⟩ := ang_sound rc g3 s0 TZ (by rw [dr]; exact s1) (by rw [dr]; exact s2) h
  unfold cor3 at h
  have sq1 {x : ℕ} {p : ℝ} (e : (x : ℝ) = p * 1073741824) (n : x ≤ 1073741824) : ((Nat.sub 1152921504606846976 (x * x) : ℕ) : ℝ) = (1 - p ^ 2) * 1152921504606846976 := by
    have le : x * x ≤ 1152921504606846976 := (Nat.mul_le_mul n n).trans (by norm_num)
    simp only [Nat.sub_eq]
    rw [Nat.cast_sub le]; push_cast; rw [e]; ring
  have hE : Fl (Nat.shiftRight Dn 58) (Tammes.Loc.D p r q) := by
    have s := shr_bd Dn 58
    rw [cD] at s
    constructor
    · have := s.1; norm_num at this; linarith
    · have := s.2; norm_num at this; linarith
  obtain ⟨a1, b1, c1, a2, b2, c2, a3, b3, c3, ⟨u1, u2, u3⟩, ⟨v1, v2, v3⟩, ⟨w1, w2, w3⟩, h⟩ := cor4_sound hp hq hr p1 q1 r1 dp (Fl.of_shr (TX.trans (by ring))) (Fl.of_shr (TY.trans (by ring))) (Fl.of_shr (TZ.trans (by ring)))
    (Fl.of_shr (sq1 ex nx)) (Fl.of_shr (sq1 ey ny)) (Fl.of_shr (sq1 ez nz)) hE rfl rfl rfl rfl rfl rfl rfl rfl rfl h
  refine ⟨s', a, b, c, a1, b1, c1, a2, b2, c2, a3, b3, c3, ⟨dp, s0, s1, s2, ea, eb, ec, u1, u2, u3, v1, v2, v3, w1, w2, w3⟩, ?_⟩
  rw [mnS_eq] at h; exact h

end Lines.TriS
#print axioms Lines.TriS.corner_sound

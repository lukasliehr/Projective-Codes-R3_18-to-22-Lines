import Tammes.LocCell
import Tammes.LocClose

/-! # Local uniqueness, part 6: the checks imply equal inner products on all edges

`X` is the reference, `Y` the other configuration, both numbered by natural numbers. Path in the space of inner products: first the products of the free edges move from
`X` to `Y`, then those of the contacts. The weighted angle sums are equal at both ends, so the mean value theorem on `n` pieces of both parts gives for each row
a linear relation between the changes `δ` of the products, with coefficients in the computed ranges. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

abbrev T3 := ℕ × ℕ × ℕ
def rot3 (f : T3) : List T3 := [f, (f.2.1, f.2.2, f.1), (f.2.2, f.1, f.2.1)]
def tri (k : Cor) : T3 := (k.a, k.b, k.c)

/-- a weighted sum of angles; `t` are the inner products -/
def Rw (w : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (C : List T3) : ℝ := (C.map fun g => w g.1 * angle (t g.2.1 g.2.2) (t g.1 g.2.1) (t g.1 g.2.2)).sum
def Fg (w : ℕ → ℝ) (t : ℕ → ℕ → ℝ) (g : T3) : ℝ := F (w g.1) (w g.2.1) (w g.2.2) (t g.2.1 g.2.2) (t g.1 g.2.1) (t g.1 g.2.2)

theorem deriv_R (w : ℕ → ℝ) {t : ℝ → ℕ → ℕ → ℝ} {t' : ℕ → ℕ → ℝ} {s : ℝ} (sym : ∀ s i j, t s i j = t s j i) (sym' : ∀ i j, t' i j = t' j i)
    (hd : ∀ i j, HasDerivAt (fun s => t s i j) (t' i j) s) : ∀ M : List T3, (∀ f ∈ M, Good (t s f.2.1 f.2.2) (t s f.1 f.2.1) (t s f.1 f.2.2)) →
    HasDerivAt (fun s => Rw w (t s) (M.flatMap rot3)) (((M.flatMap rot3).map fun g => Fg w (t s) g * t' g.2.1 g.2.2).sum) s
  | [], _ => by simpa [Rw] using hasDerivAt_const s (0:ℝ)
  | f :: M, h => by
    have ih := deriv_R w sym sym' hd M fun g hg => h g (List.mem_cons_of_mem _ hg)
    have a := face_deriv (w f.1) (w f.2.1) (w f.2.2) (hd f.2.1 f.2.2) (hd f.1 f.2.2) (hd f.1 f.2.1) (h f (List.mem_cons_self))
    have e : (fun s => Rw w (t s) ((f :: M).flatMap rot3)) = fun s => (w f.1 * angle (t s f.2.1 f.2.2) (t s f.1 f.2.1) (t s f.1 f.2.2)
        + w f.2.1 * angle (t s f.1 f.2.2) (t s f.2.1 f.2.2) (t s f.1 f.2.1) + w f.2.2 * angle (t s f.1 f.2.1) (t s f.1 f.2.2) (t s f.2.1 f.2.2)) + Rw w (t s) (M.flatMap rot3) := by
      funext s
      simp only [Rw, List.flatMap_cons, rot3, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [sym s f.2.2 f.1, sym s f.2.1 f.1, sym s f.2.2 f.2.1]
      ring
    rw [e]
    refine (a.fun_add ih).congr_deriv ?_
    simp only [List.flatMap_cons, List.map_append, List.sum_append, rot3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fg]
    rw [sym s f.2.2 f.1, sym s f.2.1 f.1, sym s f.2.2 f.2.1, sym' f.2.2 f.1]
    ring

/-- the mean value theorem on `n` pieces -/
theorem pieces {f f' : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' s) s) {n : ℕ} (hn : 0 < n) :
    ∃ ξ : ℕ → ℝ, (∀ j < n, 0 ≤ ξ j ∧ ξ j * n ≤ (j + 1 : ℕ) ∧ ξ j ≤ 1) ∧ (f 1 - f 0) * n = ∑ j ∈ Finset.range n, f' (ξ j) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have one (j : ℕ) (hj : j < n) : ∃ x : ℝ, 0 ≤ x ∧ x * n ≤ (j + 1 : ℕ) ∧ x ≤ 1 ∧ (f (((j + 1 : ℕ) : ℝ) / n) - f ((j : ℝ) / n)) * n = f' x := by
    have lt : (j:ℝ) / n < ((j + 1 : ℕ) : ℝ) / n := by rw [div_lt_div_iff_of_pos_right n0]; push_cast; linarith
    have b0 : (0:ℝ) ≤ (j:ℝ) / n := by positivity
    have b1 : ((j + 1 : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj
    have sub (x) (hx : x ∈ Set.Icc ((j:ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) : x ∈ Set.Icc (0:ℝ) 1 := ⟨b0.trans hx.1, hx.2.trans b1⟩
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' lt (fun x hx => (hf x (sub x hx)).continuousAt.continuousWithinAt)
      fun x hx => hf x (sub x (Set.Ioo_subset_Icc_self hx))
    have hx' := sub x (Set.Ioo_subset_Icc_self hx)
    refine ⟨x, hx'.1, ?_, hx'.2, ?_⟩
    · have := hx.2.le; rwa [le_div_iff₀ n0] at this
    · rw [e]
      have : ((j + 1 : ℕ) : ℝ) / n - (j:ℝ) / n = 1 / n := by push_cast; field_simp; ring
      rw [this]; field_simp
  choose! ξ h using one
  refine ⟨ξ, fun j hj => ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.1⟩, ?_⟩
  rw [← Finset.sum_congr rfl fun j hj => (h j (Finset.mem_range.mp hj)).2.2.2, ← Finset.sum_mul, Finset.sum_range_sub (fun j => f ((j:ℝ) / n))]
  simp [n0.ne']

/-! ## one corner -/

theorem all_iff {α : Type} {p : α → Bool} : ∀ {l : List α}, all p l = true ↔ ∀ a ∈ l, p a = true
  | [] => by simp [all]
  | a :: l => by simp [all, all_iff (l := l)]

def ip (Z : ℕ → V) (i j : ℕ) : ℝ := ⟪Z i, Z j⟫
theorem ip_comm (Z : ℕ → V) (i j : ℕ) : ip Z i j = ip Z j i := real_inner_comm _ _
def del (X Y : ℕ → V) (i j : ℕ) : ℝ := ip Y i j - ip X i j
theorem del_comm (X Y : ℕ → V) (i j : ℕ) : del X Y i j = del X Y j i := by unfold del; rw [ip_comm Y, ip_comm X]

/-- the data of a corner describe `X` and `Y` -/
structure Val (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (k : Cor) : Prop where
  x : In k.x (ip X k.b k.c)
  y : In k.y (ip X k.a k.b)
  z : In k.z (ip X k.a k.c)
  dx : In k.dx (del X Y k.b k.c)
  dy : In k.dy (del X Y k.a k.b)
  dz : In k.dz (del X Y k.a k.c)
  kx : k.kx = Con k.b k.c
  ky : k.ky = Con k.a k.b
  kz : k.kz = Con k.a k.c

theorem full_sound {x d : Iv} {r e s : ℝ} (hz : zero d = true) (hr : In x r) (he : In d e) (s0 : 0 ≤ s) (s1 : s ≤ 1) : In (full x d) (r + s * e) := by
  unfold zero at hz
  simp only [Bool.and_eq_true, le_iff] at hz
  have a0 : (d.lo : ℝ) ≤ 0 := by exact_mod_cast hz.1
  have a1 : (0:ℝ) ≤ d.hi := by exact_mod_cast hz.2
  unfold In full
  push_cast
  constructor
  · nlinarith [hr.1, mul_le_mul_of_nonneg_left he.1 s0, mul_nonneg (sub_nonneg.mpr s1) (neg_nonneg.mpr a0)]
  · nlinarith [hr.2, mul_le_mul_of_nonneg_left he.2 s0, mul_nonneg (sub_nonneg.mpr s1) a1]

theorem far_sound {x : Iv} {r : ℝ} (h : In x r) : |r * u| ≤ far x := by
  have := le_mx (-x.lo) x.hi
  have h1 : ((-x.lo : Int) : ℝ) ≤ far x := by exact_mod_cast this.1
  have h2 : (x.hi : ℝ) ≤ far x := by exact_mod_cast this.2
  push_cast at h1
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

theorem far_lt {x : Iv} (h : inside x = true) : far x < sc ∧ 0 ≤ far x := by
  unfold inside at h
  simp only [Bool.and_eq_true, lt_iff, le_iff] at h
  have := le_mx (-x.lo) x.hi
  constructor
  · unfold far mx; split <;> omega
  · unfold far; omega

theorem wide_sound {x y z : Iv} {a b c : ℝ} (h : wide x y z = true) (iy : inside y = true) (iz : inside z = true) (ha : In x a) (hb : In y b) (hc : In z c) :
    -(1 / 2) < (a - b * c) / √((1 - b ^ 2) * (1 - c ^ 2)) := by
  have u0 := u_pos
  have b0 := inside_sound iy hb
  have c0 := inside_sound iz hc
  have m0 : 0 < (1 - b ^ 2) * (1 - c ^ 2) := mul_pos b0 c0
  have r0 := sqrt_pos.mpr m0
  have r2 := sq_sqrt m0.le
  rw [lt_div_iff₀ r0]
  have fb := far_sound hb
  have fc := far_sound hc
  obtain ⟨gb, gb0⟩ := far_lt iy
  obtain ⟨gc, gc0⟩ := far_lt iz
  have gb' : (far y : ℝ) < u := by rw [← sc_u]; exact_mod_cast gb
  have gc' : (far z : ℝ) < u := by rw [← sc_u]; exact_mod_cast gc
  have gb0' : (0:ℝ) ≤ far y := by exact_mod_cast gb0
  have gc0' : (0:ℝ) ≤ far z := by exact_mod_cast gc0
  have prod : b * u * (c * u) ≤ far y * far z := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul fb fc (abs_nonneg _) gb0')
  have low : (b * c - a) * u ^ 2 ≤ far y * far z - u * x.lo := by nlinarith [ha.1]
  by_contra! hn
  have L0 : 0 < b * c - a := by linarith
  have key : 4 * (b * c - a) ^ 2 ≥ (1 - b ^ 2) * (1 - c ^ 2) := by nlinarith
  unfold wide at h
  split at h
  · next e =>
    rw [le_iff] at e
    have e' : (far y : ℝ) * far z ≤ u * x.lo := by rw [← sc_u]; exact_mod_cast e
    have := mul_pos L0 (pow_pos u0 2)
    linarith
  · rw [lt_iff] at h
    have h' : 4 * (((far y : ℝ) * far z - u * x.lo) * (far y * far z - u * x.lo)) < (u * u - far y * far y) * (u * u - far z * far z) := by rw [← sc_u]; exact_mod_cast h
    have p0 := mul_pos L0 (pow_pos u0 2)
    have q1 : ((b * c - a) * u ^ 2) ^ 2 ≤ ((far y : ℝ) * far z - u * x.lo) ^ 2 := pow_le_pow_left₀ p0.le low 2
    have sb : u * u - far y * far y ≤ (1 - b ^ 2) * u ^ 2 := by nlinarith [sq_abs (b * u), abs_nonneg (b * u), pow_le_pow_left₀ (abs_nonneg _) fb 2]
    have sz : u * u - far z * far z ≤ (1 - c ^ 2) * u ^ 2 := by nlinarith [sq_abs (c * u), abs_nonneg (c * u), pow_le_pow_left₀ (abs_nonneg _) fc 2]
    have q2 : (u * u - far y * far y) * (u * u - far z * far z) ≤ (1 - b ^ 2) * u ^ 2 * ((1 - c ^ 2) * u ^ 2) :=
      mul_le_mul sb sz (by nlinarith) (by positivity)
    have q3 := mul_le_mul_of_nonneg_right key (by positivity : (0:ℝ) ≤ u ^ 4)
    nlinarith

section corner
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {k : Cor}

theorem Val.good (v : Val Con X Y k) (ok : cornerOk k = true) {p q r : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (q0 : 0 ≤ q) (q1 : q ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    Good (ip X k.b k.c + p * del X Y k.b k.c) (ip X k.a k.b + q * del X Y k.a k.b) (ip X k.a k.c + r * del X Y k.a k.c) := by
  unfold cornerOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, i1⟩, i2⟩, i3⟩, d⟩ := ok
  have a1 := full_sound z1 v.x v.dx p0 p1
  have a2 := full_sound z2 v.y v.dy q0 q1
  have a3 := full_sound z3 v.z v.dz r0 r1
  refine ⟨?_, inside_sound i1 a1, inside_sound i2 a2, inside_sound i3 a3⟩
  have h := dlo_sound a1 a2 a3
  rw [lt_iff] at d
  have d' : (0:ℝ) < (dlo (full k.x k.dx) (full k.y k.dy) (full k.z k.dz) : Int) := by exact_mod_cast d
  by_contra! n
  nlinarith [mul_nonneg (pow_pos u_pos 3).le (neg_nonneg.mpr n)]

theorem Val.wide (v : Val Con X Y k) (ok : cornerOk k = true) (w : wideOk k = true) {Z : ℕ → V} (hZ : Z = X ∨ Z = Y) :
    -(1 / 2) < (ip Z k.b k.c - ip Z k.a k.b * ip Z k.a k.c) / √((1 - ip Z k.a k.b ^ 2) * (1 - ip Z k.a k.c ^ 2)) := by
  unfold cornerOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, i1⟩, i2⟩, i3⟩, d⟩ := ok
  obtain ⟨s, s0, s1, e⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i j, ip Z i j = ip X i j + s * del X Y i j := by
    rcases hZ with rfl | rfl
    · exact ⟨0, le_rfl, zero_le_one, fun i j => by ring⟩
    · exact ⟨1, zero_le_one, le_rfl, fun i j => by unfold del; ring⟩
  rw [e, e, e]
  exact wide_sound w i2 i3 (full_sound z1 v.x v.dx s0 s1) (full_sound z2 v.y v.dy s0 s1) (full_sound z3 v.z v.dz s0 s1)

/-- the products on the two parts of the path: `false` moves the free edges, `true` the contacts -/
def pth (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (leg : Bool) (s : ℝ) (i j : ℕ) : ℝ :=
  ip X i j + (if Con i j = leg then s else if leg then 1 else 0) * del X Y i j

theorem time_sound {leg c : Bool} {s : ℝ} {j n : ℕ} (s0 : 0 ≤ s) (s1 : s * n ≤ j) :
    0 ≤ (if c = leg then s else if leg then 1 else 0 : ℝ) ∧ (if c = leg then s else if leg then 1 else 0 : ℝ) * n ≤ (time leg c j n : ℝ) := by
  cases leg <;> cases c <;> simp [time, s0, s1]

theorem Val.cell (v : Val Con X Y k) (ok : cornerOk k = true) {j n : ℕ} (hn : 0 < n) (hc : cellOk k j n = true) {s : ℝ} (s0 : 0 ≤ s) (s1 : s * n ≤ j) (w : ℕ → Int) :
    (flo (cell k j n) (w k.a) (w k.b) (w k.c) : ℝ) ≤ Fg (fun i => (w i : ℝ)) (pth Con X Y (Con k.b k.c) s) (tri k) * u ^ 2 ∧
    Fg (fun i => (w i : ℝ)) (pth Con X Y (Con k.b k.c) s) (tri k) * u ^ 2 ≤ (fhi (cell k j n) (w k.a) (w k.b) (w k.c) : ℝ) := by
  unfold cornerOk zero at ok
  simp only [Bool.and_eq_true, le_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, i1⟩, i2⟩, i3⟩, d⟩ := ok
  have t1 := time_sound (leg := Con k.b k.c) (c := Con k.b k.c) s0 s1
  have t2 := time_sound (leg := Con k.b k.c) (c := Con k.a k.b) s0 s1
  have t3 := time_sound (leg := Con k.b k.c) (c := Con k.a k.c) s0 s1
  have a1 := mv_sound v.x v.dx z1.1 z1.2 hn t1.1 t1.2
  have a2 := mv_sound v.y v.dy z2.1 z2.2 hn t2.1 t2.2
  have a3 := mv_sound v.z v.dz z3.1 z3.2 hn t3.1 t3.2
  unfold cellOk bx by' bz at hc
  rw [v.kx, v.ky, v.kz] at hc
  have h := cell_sound (w k.a) (w k.b) (w k.c) (na := k.a) (nb := k.b) (nc := k.c) hc a1 a2 a3
  unfold K.cell mkCell bx by' bz
  unfold K.cell mkCell bx by' bz at h
  rw [v.kx, v.ky, v.kz] at h ⊢
  exact h.2
end corner

/-! ## all corners -/

/-- the checks -/
structure Checks (m n : ℕ) (Ws : List ℕ) (es : List Edge) (M : List T3) (ch : List (ℕ × ℕ × List ℕ)) (Lo : T3 → Bool) : Prop where
  pos : 0 < n
  edges : ∀ e ∈ es, edgeOk m n Ws e = true
  corners : ∀ e ∈ es, cornerOk e.c1 = true ∧ cornerOk e.c2 = true
  wide : ∀ e ∈ es, (Lo (tri e.c1) = false → wideOk e.c1 = true) ∧ (Lo (tri e.c2) = false → wideOk e.c2 = true)
  own : ownOk 0 es = true
  twin : ∀ e ∈ es, twin e = true
  perm : (es.flatMap fun e => [tri e.c1, tri e.c2]).Perm (M.flatMap rot3)
  chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm (M.flatMap rot3)
  short : ∀ c ∈ ch, 2 * (c.2.2.length + 1) + ((arcs c.2.1 c.2.1 c.2.2).filter fun p => Lo (c.1, p)).length ≤ 12

/-- the two configurations -/
structure Pair (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (es : List Edge) (M : List T3) : Prop where
  nX : ∀ i, ‖X i‖ = 1
  nY : ∀ i, ‖Y i‖ = 1
  oX : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (X f.1) (X f.2.1) (X f.2.2)
  oY : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (Y f.1) (Y f.2.1) (Y f.2.2)
  val : ∀ e ∈ es, Val Con X Y e.c1 ∧ Val Con X Y e.c2
  symm : ∀ i j, Con i j = Con j i
  con : ∀ i j, Con i j = true → del X Y i j ≤ 0

theorem mem_rot3 {P : T3 → Prop} {M : List T3} (h : ∀ f ∈ M, P f) (r : ∀ f, P f → P (f.2.1, f.2.2, f.1)) : ∀ g ∈ M.flatMap rot3, P g := by
  intro g hg
  obtain ⟨f, hf, hg⟩ := List.mem_flatMap.mp hg
  have a := h f hf
  simp only [rot3, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact a
  · exact r _ a
  · exact r _ (r _ a)

theorem sum_swap {α : Type} (a : ℕ → α → ℝ) (n : ℕ) : ∀ C : List α, ∑ j ∈ Finset.range n, (C.map (a j)).sum = (C.map fun g => ∑ j ∈ Finset.range n, a j g).sum
  | [] => by simp
  | g :: C => by simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, sum_swap a n C]

section main
variable {m n : ℕ} {Ws : List ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {Lo : T3 → Bool} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- both configurations have the angle sums `2π` -/
theorem Checks.angles (c : Checks m n Ws es M ch Lo) (p : Pair Con X Y es M) {Z : ℕ → V} (hZ : Z = X ∨ Z = Y) (w : ℕ → ℝ) :
    Rw w (ip Z) (M.flatMap rot3) = (ch.map fun c => w c.1 * (2 * π)).sum := by
  have nZ : ∀ i, ‖Z i‖ = 1 := by rcases hZ with rfl | rfl; exacts [p.nX, p.nY]
  obtain ⟨e, he, oZ⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2) := by rcases hZ with rfl | rfl; exacts [p.oX, p.oY]
  have o := mem_rot3 (P := fun f => 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) oZ fun f h => by convert h using 2; unfold det3; ring
  unfold Rw
  rw [← (c.chains.map _).sum_eq]
  have key : ∀ L : List (ℕ × ℕ × List ℕ), (∀ c ∈ L, c ∈ ch) →
      ((L.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).map fun g => w g.1 * angle (ip Z g.2.1 g.2.2) (ip Z g.1 g.2.1) (ip Z g.1 g.2.2)).sum
        = (L.map fun c => w c.1 * (2 * π)).sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have ha := hL a List.mem_cons_self
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun c hc => hL c (List.mem_cons_of_mem _ hc), List.map_cons, List.sum_cons, List.map_map]
      congr 1
      have s := angle_sum nZ he a.1 a.2.1 a.2.2 (fun p => Lo (a.1, p)) (c.short a ha) fun q hq => by
        have g : ((a.1, q) : T3) ∈ M.flatMap rot3 := c.chains.subset (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
        refine ⟨o _ g, fun lo => ?_⟩
        obtain ⟨e', he', hg⟩ := List.mem_flatMap.mp (c.perm.symm.subset g)
        have v := p.val e' he'
        have k := c.corners e' he'
        have kw := c.wide e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with h | h
        · have := v.1.wide k.1 (kw.1 (h ▸ lo)) hZ
          have e1 : a.1 = e'.c1.a := congrArg Prod.fst h
          have e2 : q.1 = e'.c1.b := congrArg (fun t => t.2.1) h
          have e3 : q.2 = e'.c1.c := congrArg (fun t => t.2.2) h
          rw [e1, e2, e3]; exact this
        · have := v.2.wide k.2 (kw.2 (h ▸ lo)) hZ
          have e1 : a.1 = e'.c2.a := congrArg Prod.fst h
          have e2 : q.1 = e'.c2.b := congrArg (fun t => t.2.1) h
          have e3 : q.2 = e'.c2.c := congrArg (fun t => t.2.2) h
          rw [e1, e2, e3]; exact this
      rw [← s, ← List.sum_map_mul_left]
      rfl
  exact key ch fun _ h => h

theorem Checks.good (c : Checks m n Ws es M ch Lo) (p : Pair Con X Y es M) (leg : Bool) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    ∀ f ∈ M, Good (pth Con X Y leg s f.2.1 f.2.2) (pth Con X Y leg s f.1 f.2.1) (pth Con X Y leg s f.1 f.2.2) := by
  intro f hf
  have g : f ∈ M.flatMap rot3 := List.mem_flatMap.mpr ⟨f, hf, by simp [rot3]⟩
  obtain ⟨e, he, hg⟩ := List.mem_flatMap.mp (c.perm.symm.subset g)
  have v := p.val e he
  have k := c.corners e he
  have b (i j) : 0 ≤ (if Con i j = leg then s else if leg then 1 else 0 : ℝ) ∧ (if Con i j = leg then s else if leg then 1 else 0 : ℝ) ≤ 1 := by
    split_ifs <;> constructor <;> linarith
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact v.1.good k.1 (b _ _).1 (b _ _).2 (b _ _).1 (b _ _).2 (b _ _).1 (b _ _).2
  · exact v.2.good k.2 (b _ _).1 (b _ _).2 (b _ _).1 (b _ _).2 (b _ _).1 (b _ _).2

/-- **The linear relation of a row.** -/
theorem Checks.relation (c : Checks m n Ws es M ch Lo) (p : Pair Con X Y es M) (W : ℕ) :
    ∃ J : Edge → ℝ, (∀ e ∈ es, (sumLo m W (cells e n n) : ℝ) ≤ J e * u ^ 2 ∧ J e * u ^ 2 ≤ (sumHi m W (cells e n n) : ℝ)) ∧
      (es.map fun e => J e * del X Y e.c1.b e.c1.c).sum = 0 := by
  let w : ℕ → ℝ := fun i => (wt m W i : ℝ)
  let C := M.flatMap rot3
  let t' (leg : Bool) (i j : ℕ) : ℝ := if Con i j = leg then del X Y i j else 0
  have dt (leg : Bool) (s : ℝ) (i j : ℕ) : HasDerivAt (fun s => pth Con X Y leg s i j) (t' leg i j) s := by
    by_cases h : Con i j = leg
    · simp only [pth, t', h, if_true]
      exact (((hasDerivAt_id' s).mul_const _).const_add _).congr_deriv (one_mul _)
    · simp only [pth, t', h, if_false]
      exact hasDerivAt_const _ _
  have ps (leg : Bool) (s : ℝ) (i j : ℕ) : pth Con X Y leg s i j = pth Con X Y leg s j i := by unfold pth; rw [ip_comm X, del_comm X Y, p.symm i j]
  have ts (leg : Bool) (i j : ℕ) : t' leg i j = t' leg j i := by simp only [t']; rw [del_comm X Y, p.symm i j]
  have D (leg : Bool) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) := deriv_R w (ps leg) (ts leg) (dt leg s) M (c.good p leg hs.1 hs.2)
  choose ξ h1 h2 using fun leg => pieces (D leg) c.pos
  let H (g : T3) : ℝ := ∑ j ∈ Finset.range n, Fg w (pth Con X Y (Con g.2.1 g.2.2) (ξ (Con g.2.1 g.2.2) j)) g
  have zero : (C.map fun g => H g * del X Y g.2.1 g.2.2).sum = 0 := by
    have s1 := h2 false
    have s2 := h2 true
    have e0 : pth Con X Y false 0 = ip X := by funext i j; simp [pth]
    have e1 : pth Con X Y false 1 = pth Con X Y true 0 := by funext i j; cases h : Con i j <;> simp [pth, h]
    have e2 : pth Con X Y true 1 = ip Y := by funext i j; simp [pth, del]
    have a : (Rw w (pth Con X Y false 1) C - Rw w (pth Con X Y false 0) C) * n + (Rw w (pth Con X Y true 1) C - Rw w (pth Con X Y true 0) C) * n = 0 := by
      rw [e0, e1, e2, c.angles p (Or.inl rfl), c.angles p (Or.inr rfl)]; ring
    rw [s1, s2, ← Finset.sum_add_distrib] at a
    simp only [← List.sum_map_add] at a
    rw [sum_swap] at a
    refine Eq.trans ?_ a
    congr 1
    refine List.map_congr_left fun g _ => ?_
    simp only [H, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : Con g.2.1 g.2.2 <;> simp [t', h]
  refine ⟨fun e => H (tri e.c1) + H (tri e.c2), fun e he => ?_, ?_⟩
  · have v := p.val e he
    have k := c.corners e he
    have eo := c.edges e he
    unfold edgeOk at eo
    rw [Bool.and_eq_true] at eo
    have cl : ∀ J ≤ n, cellsOk e n J = true →
        (sumLo m W (cells e n J) : ℝ) ≤ (∑ j ∈ Finset.range J, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
          + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * u ^ 2 ∧
        (∑ j ∈ Finset.range J, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
          + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * u ^ 2 ≤ (sumHi m W (cells e n J) : ℝ) := by
      intro J
      induction J with
      | zero => intro _ _; simp [cells, sumLo, sumHi]
      | succ J ih =>
        intro hJ ok
        simp only [cellsOk, Bool.and_eq_true] at ok
        obtain ⟨i1, i2⟩ := ih (by omega) ok.2
        obtain ⟨x0, x1, _⟩ := h1 (Con e.c1.b e.c1.c) J (by omega)
        obtain ⟨y0, y1, _⟩ := h1 (Con e.c2.b e.c2.c) J (by omega)
        obtain ⟨a1, a2⟩ := v.1.cell k.1 c.pos ok.1.1 x0 x1 (wt m W)
        obtain ⟨b1, b2⟩ := v.2.cell k.2 c.pos ok.1.2 y0 y1 (wt m W)
        rw [Finset.sum_range_succ]
        simp only [cells, sumLo, sumHi]
        push_cast
        constructor
        · refine (add_le_add a1 (add_le_add b1 i1)).trans_eq ?_
          simp only [w]; ring
        · refine le_trans (le_of_eq ?_) (add_le_add a2 (add_le_add b2 i2))
          simp only [w]; ring
    have := cl n le_rfl eo.1
    rw [Finset.sum_add_distrib] at this
    exact this
  · rw [← (c.perm.map _).sum_eq] at zero
    refine Eq.trans ?_ zero
    have key : ∀ L : List Edge, (∀ e ∈ L, e ∈ es) → (L.map fun e => (H (tri e.c1) + H (tri e.c2)) * del X Y e.c1.b e.c1.c).sum
        = ((L.flatMap fun e => [tri e.c1, tri e.c2]).map fun g => H g * del X Y g.2.1 g.2.2).sum := by
      intro L
      induction L with
      | nil => intro _; rfl
      | cons e L ih =>
        intro hL
        have tw := c.twin e (hL e List.mem_cons_self)
        unfold K.twin at tw
        simp only [Bool.and_eq_true, Nat.beq_eq] at tw
        rw [List.map_cons, List.sum_cons, ih fun e he => hL e (List.mem_cons_of_mem _ he), List.flatMap_cons, List.map_append, List.sum_append]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tri]
        rw [tw.1.1, tw.1.2, del_comm X Y e.c1.c]; ring
    exact key es fun _ h => h

/-- the leading entries of a row have the same sign -/
theorem winner (d : Edge → ℝ) (hc : ∀ e : Edge, e.c1.kx = true → d e ≤ 0) : ∀ (es : List Edge) (k : ℕ), ownOk k es = true →
    (∀ e ∈ es, (e.own = 0 ∧ d e ≤ 0) ∨ k < e.own) ∧ ∀ r, ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ ∀ e ∈ es, e.own = r → t * d e = |d e|
  | [], _, _ => ⟨by simp, fun _ => ⟨1, Or.inl rfl, by simp⟩⟩
  | a :: es, k, h => by
    unfold ownOk at h
    split at h
    · next hk =>
      rw [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨i1, i2⟩ := winner d hc es k h.2
      refine ⟨fun e he => ?_, fun r => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inl ⟨h.1, hc _ hk⟩
        · exact i1 e he
      · rcases Nat.eq_zero_or_pos r with rfl | hr
        · refine ⟨-1, Or.inr rfl, fun e he ho => ?_⟩
          have : d e ≤ 0 := by
            rcases List.mem_cons.mp he with rfl | he
            · exact hc _ hk
            · rcases i1 e he with q | q
              · exact q.2
              · omega
          rw [abs_of_nonpos this]; ring
        · obtain ⟨t, ht, q⟩ := i2 r
          refine ⟨t, ht, fun e he ho => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · omega
          · exact q e he ho
    · next hk =>
      rw [Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨i1, i2⟩ := winner d hc es (k + 1) h.2
      refine ⟨fun e he => ?_, fun r => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr (by omega)
        · rcases i1 e he with q | q
          · exact Or.inl q
          · exact Or.inr (by omega)
      · by_cases hr : r = k + 1
        · subst hr
          obtain ⟨t, ht, q⟩ : ∃ t : ℝ, (t = 1 ∨ t = -1) ∧ t * d a = |d a| := by
            rcases le_total 0 (d a) with s | s
            · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg s]; ring⟩
            · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos s]; ring⟩
          refine ⟨t, ht, fun e he ho => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · exact q
          · rcases i1 e he with q | q <;> omega
        · obtain ⟨t, ht, q⟩ := i2 r
          refine ⟨t, ht, fun e he ho => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · omega
          · exact q e he ho

/-- **All products on the edges agree.** -/
theorem Checks.equal (c : Checks m n Ws es M ch Lo) (p : Pair Con X Y es M) : ∀ e ∈ es, ip Y e.c1.b e.c1.c = ip X e.c1.b e.c1.c := by
  classical
  let d (e : Edge) : ℝ := if e ∈ es then del X Y e.c1.b e.c1.c else 0
  have hd (e) (he : e ∈ es) : d e = del X Y e.c1.b e.c1.c := if_pos he
  have hc (e : Edge) (k : e.c1.kx = true) : d e ≤ 0 := by
    by_cases he : e ∈ es
    · rw [hd e he]; exact p.con _ _ (by rw [← (p.val e he).1.kx, k])
    · exact (if_neg he).le
  have win := (winner d hc es 0 c.own).2
  have u2 : 0 < u ^ 2 := pow_pos u_pos 2
  have row (r W : ℕ) : (es.map fun e => (part m W (cells e n n) e.own r : ℝ) * |d e|).sum ≤ 0 := by
    obtain ⟨J, hJ, h0⟩ := c.relation p W
    obtain ⟨t, ht, hw⟩ := win r
    have le : (es.map fun e => (part m W (cells e n n) e.own r : ℝ) * |d e|).sum ≤ (es.map fun e => t * u ^ 2 * (J e * del X Y e.c1.b e.c1.c)).sum := by
      refine List.sum_le_sum fun e he => ?_
      obtain ⟨j1, j2⟩ := hJ e he
      rw [← hd e he]
      unfold part
      split
      · next hb =>
        rw [Nat.beq_eq] at hb
        have := hw e he hb
        calc (sumLo m W (cells e n n) : ℝ) * |d e| ≤ J e * u ^ 2 * |d e| := mul_le_mul_of_nonneg_right j1 (abs_nonneg _)
          _ = _ := by rw [← this]; ring
      · have m1 := le_mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n))
        have q1 : -(sumLo m W (cells e n n) : ℝ) ≤ (mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) : Int) := by exact_mod_cast m1.1
        have q2 : (sumHi m W (cells e n n) : ℝ) ≤ (mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) : Int) := by exact_mod_cast m1.2
        generalize mx (-sumLo m W (cells e n n)) (sumHi m W (cells e n n)) = Q at *
        have b : |J e * u ^ 2| ≤ Q := abs_le.mpr ⟨by linarith, by linarith⟩
        have b2 : |t * (J e * u ^ 2) * d e| ≤ Q * |d e| := by
          rw [abs_mul, abs_mul]
          have : |t| = 1 := by rcases ht with rfl | rfl <;> simp
          rw [this, one_mul]
          exact mul_le_mul_of_nonneg_right b (abs_nonneg _)
        push_cast
        have := (abs_le.mp b2).1
        linarith
    refine le.trans_eq ?_
    rw [List.sum_map_mul_left, h0, mul_zero]
  have tot : ∀ (Ws : List ℕ) (r : ℕ), (es.map fun e => (total m (cells e n n) e.own r Ws : ℝ) * |d e|).sum ≤ 0 := by
    intro Ws
    induction Ws with
    | nil => intro r; simp [total]
    | cons W Ws ih =>
      intro r
      have := add_nonpos (row r W) (ih (r + 1))
      rw [← List.sum_map_add] at this
      refine le_of_eq_of_le ?_ this
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp only [total]; push_cast; ring
  have pos (e) (he : e ∈ es) : (0:ℝ) < total m (cells e n n) e.own 0 Ws := by
    have := c.edges e he
    unfold edgeOk at this
    rw [Bool.and_eq_true, lt_iff] at this
    exact_mod_cast this.2
  intro e he
  have z : (total m (cells e n n) e.own 0 Ws : ℝ) * |d e| ≤ 0 := by
    refine le_trans ?_ (tot Ws 0)
    refine List.single_le_sum ?_ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    exact mul_nonneg (pos e' he').le (abs_nonneg _)
  have z' : |d e| = 0 := le_antisymm (by by_contra! q; exact absurd z (not_le.mpr (mul_pos (pos e he) q))) (abs_nonneg _)
  have := abs_eq_zero.mp z'
  rw [hd e he] at this
  unfold del at this
  linarith
end main

end Tammes.Loc.K

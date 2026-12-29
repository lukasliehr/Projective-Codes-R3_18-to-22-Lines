import Tammes.LocTree
import Tammes.LocSumK

/-! # Angle sums with three classes of corners, and the linear relation of a row for any two configurations in a box

`angle_sum_w`: vertices of degree 7 are possible if enough corners stay below 90 degrees. `BaseW.relation`: for every weight of the vertices. -/

noncomputable section
namespace Tammes.Loc
open Real ComplexConjugate
open scoped RealInnerProductSpace

/-- **The angle sum with three classes of corners**: angles below `π/2`, `2π/3`, `π` have the weights 3, 4, 6. -/
theorem angle_sum_w {ι : Type*} {Y : ι → V} (hY : ∀ i, ‖Y i‖ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) (v u : ι) (l : List ι) (k : ι × ι → ℕ)
    (hl : ((arcs u u l).map k).sum ≤ 24)
    (h : ∀ p ∈ arcs u u l, 0 < e * det3 (Y v) (Y p.1) (Y p.2) ∧
      ((k p = 3 ∧ 0 < (⟪Y p.1, Y p.2⟫ - ⟪Y v, Y p.1⟫ * ⟪Y v, Y p.2⟫) / √((1 - ⟪Y v, Y p.1⟫ ^ 2) * (1 - ⟪Y v, Y p.2⟫ ^ 2))) ∨
       (k p = 4 ∧ -(1 / 2) < (⟪Y p.1, Y p.2⟫ - ⟪Y v, Y p.1⟫ * ⟪Y v, Y p.2⟫) / √((1 - ⟪Y v, Y p.1⟫ ^ 2) * (1 - ⟪Y v, Y p.2⟫ ^ 2))) ∨ k p = 6)) :
    ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum = 2 * π := by
  obtain ⟨ζ, hz⟩ := frame (hY v) he
  have tele : ∀ (l : List ι) (x : ι), (∀ p ∈ arcs u x l, 0 < e * det3 (Y v) (Y p.1) (Y p.2)) →
      ((((arcs u x l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum : ℝ) : Real.Angle)
        = ((ζ (Y u)).arg : Real.Angle) - ((ζ (Y x)).arg : Real.Angle) := by
    intro l
    induction l with
    | nil =>
      intro x hx
      simp only [arcs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (angle_coe (hY x) (hY u) hz (hx (x, u) (by simp [arcs]))).2.2.2.1
    | cons y l ih =>
      intro x hx
      simp only [arcs, List.map_cons, List.sum_cons, Real.Angle.coe_add]
      rw [ih y fun p hp => hx p (by simp [arcs, hp]), (angle_coe (hY x) (hY y) hz (hx (x, y) (by simp [arcs]))).2.2.2.1]
      abel
  have t := tele l u fun p hp => (h p hp).1
  rw [sub_self] at t
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp t
  have pos : 0 < ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum := by
    refine List.sum_pos _ (fun x hx => ?_) (by cases l <;> simp [arcs])
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (angle_coe (hY p.1) (hY p.2) hz (h p hp).1).2.2.1
  have small : ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum < 4 * π := by
    have third : arccos (-(1 / 2)) = 2 * π / 3 := by
      rw [arccos_neg, ← cos_pi_div_three, arccos_cos (by positivity) (by linarith [pi_pos])]; ring
    have b : ∀ p ∈ arcs u u l, angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫ < (k p : ℝ) * (π / 6) := by
      intro p hp
      have c := h p hp
      have a0 := angle_coe (hY p.1) (hY p.2) hz c.1
      have a1 := a0.2.2.1
      have le1 : (⟪Y p.1, Y p.2⟫ - ⟪Y v, Y p.1⟫ * ⟪Y v, Y p.2⟫) / √((1 - ⟪Y v, Y p.1⟫ ^ 2) * (1 - ⟪Y v, Y p.2⟫ ^ 2)) ≤ 1 := by
        by_contra! hc
        rw [angle, arccos_of_one_le hc.le] at a1
        exact lt_irrefl _ a1
      rcases c.2 with ⟨e, c2⟩ | ⟨e, c2⟩ | e
      · rw [e, angle]
        have := strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, le1⟩ c2
        rw [arccos_zero] at this
        push_cast; linarith
      · rw [e, angle]
        have := strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, le1⟩ c2
        rw [third] at this
        push_cast; linarith
      · rw [e]; push_cast; linarith [a0.2.2.2.2]
    have t : ∀ L : List (ι × ι), L ≠ [] → (∀ p ∈ L, angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫ < (k p : ℝ) * (π / 6)) →
        (L.map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum < (((L.map k).sum : ℕ) : ℝ) * (π / 6) := by
      intro L
      induction L with
      | nil => intro h; exact absurd rfl h
      | cons x L ih =>
        intro _ hx
        have h1 := hx x (by simp)
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
        rcases eq_or_ne L [] with rfl | ne
        · simpa using h1
        · exact add_lt_add h1 (ih ne fun y hy => hx y (by simp [hy]))
    have s1 := t _ (by cases l <;> simp [arcs]) b
    have : (((arcs u u l).map k).sum : ℝ) ≤ 24 := by exact_mod_cast hl
    nlinarith [pi_pos]
  rw [← hn] at pos small ⊢
  rw [zsmul_eq_mul] at pos small ⊢
  have p1 : (0:ℝ) < n := by nlinarith [pi_pos]
  have p2 : (n:ℝ) < 2 := by nlinarith [pi_pos]
  have : n = 1 := by
    have a : 0 < n := by exact_mod_cast p1
    have b : n < 2 := by exact_mod_cast p2
    omega
  rw [this]; simp

end Tammes.Loc

namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

/-- a corner has the class `n` -/
def Cls (n : ℕ) (k : Cor) : Prop := (n = 3 ∧ acuteOk k = true) ∨ (n = 4 ∧ wideOk k = true) ∨ n = 6

theorem cls_sound {A L : List N3} {k : Cor} (h : clsOk A L k = true) : Cls (cls A L (tri k)) k := by
  unfold clsOk at h
  unfold cls tri Cls
  cases a : A.elem (k.a, k.b, k.c) <;> rw [a] at h
  · cases l : L.elem (k.a, k.b, k.c) <;> rw [l] at h
    · exact Or.inr (Or.inl ⟨rfl, by simpa using h⟩)
    · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨rfl, h⟩

theorem acute_sound {x y z : Iv} {a b c : ℝ} (h : lt (far y * far z) (sc * x.lo) = true) (iy : inside y = true) (iz : inside z = true) (ha : In x a) (hb : In y b) (hc : In z c) :
    0 < (a - b * c) / √((1 - b ^ 2) * (1 - c ^ 2)) := by
  have u0 := u_pos
  have r0 := sqrt_pos.mpr (mul_pos (inside_sound iy hb) (inside_sound iz hc))
  refine div_pos ?_ r0
  have fb := far_sound hb
  have fc := far_sound hc
  have gb0' : (0:ℝ) ≤ far y := by exact_mod_cast (far_lt iy).2
  have prod : b * u * (c * u) ≤ far y * far z := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul fb fc (abs_nonneg _) gb0')
  rw [lt_iff] at h
  have h' : (far y : ℝ) * far z < u * x.lo := by rw [← sc_u]; exact_mod_cast h
  have a1 : u * x.lo ≤ u * (a * u) := mul_le_mul_of_nonneg_left ha.1 u0.le
  by_contra! n
  nlinarith [mul_nonneg (pow_pos u0 2).le (neg_nonneg.mpr n)]

/-- the angle at a corner of the class `n`, in both configurations -/
theorem Val.cls {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {k : Cor} {n : ℕ} (v : Val Con X Y k) (ok : cornerOk k = true) (w : Cls n k) {Z : ℕ → V} (hZ : Z = X ∨ Z = Y) :
    (n = 3 ∧ 0 < (ip Z k.b k.c - ip Z k.a k.b * ip Z k.a k.c) / √((1 - ip Z k.a k.b ^ 2) * (1 - ip Z k.a k.c ^ 2))) ∨
    (n = 4 ∧ -(1 / 2) < (ip Z k.b k.c - ip Z k.a k.b * ip Z k.a k.c) / √((1 - ip Z k.a k.b ^ 2) * (1 - ip Z k.a k.c ^ 2))) ∨ n = 6 := by
  rcases w with ⟨e, w⟩ | ⟨e, w⟩ | e
  · refine Or.inl ⟨e, ?_⟩
    unfold cornerOk at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨⟨z1, z2⟩, z3⟩, i1⟩, i2⟩, i3⟩, d⟩ := ok
    obtain ⟨s, s0, s1, e⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ ∀ i j, ip Z i j = ip X i j + s * del X Y i j := by
      rcases hZ with rfl | rfl
      · exact ⟨0, le_rfl, zero_le_one, fun i j => by ring⟩
      · exact ⟨1, zero_le_one, le_rfl, fun i j => by unfold del; ring⟩
    rw [e, e, e]
    exact acute_sound w i2 i3 (full_sound z1 v.x v.dx s0 s1) (full_sound z2 v.y v.dy s0 s1) (full_sound z3 v.z v.dz s0 s1)
  · exact Or.inr (Or.inl ⟨e, v.wide ok w hZ⟩)
  · exact Or.inr (Or.inr e)

/-- the old form of the condition (weights 2 and 3, sum at most 12) -/
theorem short_w {α : Type*} (s : α → Bool) (l : List α) (h : 2 * l.length + (l.filter s).length ≤ 12) : (l.map fun p => if s p then 6 else 4).sum ≤ 24 := by
  have : (l.map fun p => if s p then 6 else 4).sum = 2 * (2 * l.length + (l.filter s).length) := by
    clear h
    induction l with
    | nil => rfl
    | cons a l ih => cases e : s a <;> simp [e, ih] <;> ring
  omega

/-- the checks that do not depend on the weights (`Base` of `Tammes/LocTree.lean` with classes of corners) -/
structure BaseW (n : ℕ) (es : List Edge) (M : List T3) (ch : List (ℕ × ℕ × List ℕ)) (cl : T3 → ℕ) : Prop where
  pos : 0 < n
  corners : ∀ e ∈ es, cornerOk e.c1 = true ∧ cornerOk e.c2 = true
  cls : ∀ e ∈ es, Cls (cl (tri e.c1)) e.c1 ∧ Cls (cl (tri e.c2)) e.c2
  twin : ∀ e ∈ es, twin e = true
  perm : (es.flatMap fun e => [tri e.c1, tri e.c2]).Perm (M.flatMap rot3)
  chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm (M.flatMap rot3)
  short : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => cl (c.1, p)).sum ≤ 24

section main
variable {n : ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- both configurations have the angle sums `2π` -/
theorem BaseW.angles (c : BaseW n es M ch cl) (p : Two Con X Y es M) {Z : ℕ → V} (hZ : Z = X ∨ Z = Y) (w : ℕ → ℝ) :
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
      have s := angle_sum_w nZ he a.1 a.2.1 a.2.2 (fun p => cl (a.1, p)) (c.short a ha) fun q hq => by
        have g : ((a.1, q) : T3) ∈ M.flatMap rot3 := c.chains.subset (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨q, hq, rfl⟩⟩)
        refine ⟨o _ g, ?_⟩
        obtain ⟨e', he', hg⟩ := List.mem_flatMap.mp (c.perm.symm.subset g)
        have v := p.val e' he'
        have k := c.corners e' he'
        have kw := c.cls e' he'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with h | h
        · have := v.1.cls k.1 kw.1 hZ
          have e1 : a.1 = e'.c1.a := congrArg Prod.fst h
          have e2 : q.1 = e'.c1.b := congrArg (fun t => t.2.1) h
          have e3 : q.2 = e'.c1.c := congrArg (fun t => t.2.2) h
          show (cl (a.1, q) = 3 ∧ _) ∨ (cl (a.1, q) = 4 ∧ _) ∨ cl (a.1, q) = 6
          rw [show cl (a.1, q) = cl (tri e'.c1) from congrArg cl h, e1, e2, e3]; exact this
        · have := v.2.cls k.2 kw.2 hZ
          have e1 : a.1 = e'.c2.a := congrArg Prod.fst h
          have e2 : q.1 = e'.c2.b := congrArg (fun t => t.2.1) h
          have e3 : q.2 = e'.c2.c := congrArg (fun t => t.2.2) h
          show (cl (a.1, q) = 3 ∧ _) ∨ (cl (a.1, q) = 4 ∧ _) ∨ cl (a.1, q) = 6
          rw [show cl (a.1, q) = cl (tri e'.c2) from congrArg cl h, e1, e2, e3]; exact this
      rw [← s, ← List.sum_map_mul_left]
      rfl
  exact key ch fun _ h => h

theorem BaseW.good (c : BaseW n es M ch cl) (p : Two Con X Y es M) (leg : Bool) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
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

/-- **The linear relation of a row**, with the points `ξ` of the path. -/
theorem BaseW.relation (c : BaseW n es M ch cl) (p : Two Con X Y es M) (w : ℕ → ℝ) :
    ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.c1.b e.c1.c) (ξ (Con e.c1.b e.c1.c) j)) (tri e.c1)
        + Fg w (pth Con X Y (Con e.c2.b e.c2.c) (ξ (Con e.c2.b e.c2.c) j)) (tri e.c2))) * del X Y e.c1.b e.c1.c).sum = 0 := by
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
  choose ξ h1 h2 using fun leg => pieces2 (D leg) c.pos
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
  refine ⟨ξ, h1, ?_⟩
  simp only [Finset.sum_add_distrib]
  rw [← (c.perm.map _).sum_eq] at zero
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

end main


end Tammes.Loc.K

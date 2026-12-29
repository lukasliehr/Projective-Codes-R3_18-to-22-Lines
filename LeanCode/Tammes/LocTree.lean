import Tammes.LocHoles
import Tammes.LocTreeK

/-! # The relations between two configurations with the same triangulation

`Two`: two configurations and their triangulation. `Base.relation`: a weighted sum of the differences of the angle sums at the vertices is a linear relation between the
differences of the inner products at the edges. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

/-- the mean value theorem on `n` pieces -/
theorem pieces2 {f f' : ℝ → ℝ} (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (f' s) s) {n : ℕ} (hn : 0 < n) :
    ∃ ξ : ℕ → ℝ, (∀ j < n, (j:ℝ) ≤ ξ j * n ∧ ξ j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ j ∧ ξ j ≤ 1) ∧ (f 1 - f 0) * n = ∑ j ∈ Finset.range n, f' (ξ j) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have one (j : ℕ) (hj : j < n) : ∃ x : ℝ, (j:ℝ) ≤ x * n ∧ x * n ≤ (j + 1 : ℕ) ∧ 0 ≤ x ∧ x ≤ 1 ∧ (f (((j + 1 : ℕ) : ℝ) / n) - f ((j : ℝ) / n)) * n = f' x := by
    have lt : (j:ℝ) / n < ((j + 1 : ℕ) : ℝ) / n := by rw [div_lt_div_iff_of_pos_right n0]; push_cast; linarith
    have b0 : (0:ℝ) ≤ (j:ℝ) / n := by positivity
    have b1 : ((j + 1 : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one n0]; exact_mod_cast hj
    have sub (x) (hx : x ∈ Set.Icc ((j:ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) : x ∈ Set.Icc (0:ℝ) 1 := ⟨b0.trans hx.1, hx.2.trans b1⟩
    obtain ⟨x, hx, e⟩ := exists_hasDerivAt_eq_slope f f' lt (fun x hx => (hf x (sub x hx)).continuousAt.continuousWithinAt)
      fun x hx => hf x (sub x (Set.Ioo_subset_Icc_self hx))
    have hx' := sub x (Set.Ioo_subset_Icc_self hx)
    refine ⟨x, ?_, ?_, hx'.1, hx'.2, ?_⟩
    · have := hx.1.le; rwa [div_le_iff₀ n0] at this
    · have := hx.2.le; rwa [le_div_iff₀ n0] at this
    · rw [e]
      have : ((j + 1 : ℕ) : ℝ) / n - (j:ℝ) / n = 1 / n := by push_cast; field_simp; ring
      rw [this]; field_simp
  choose! ξ h using one
  refine ⟨ξ, fun j hj => ⟨(h j hj).1, (h j hj).2.1, (h j hj).2.2.1, (h j hj).2.2.2.1⟩, ?_⟩
  rw [← Finset.sum_congr rfl fun j hj => (h j (Finset.mem_range.mp hj)).2.2.2.2, ← Finset.sum_mul, Finset.sum_range_sub (fun j => f ((j:ℝ) / n))]
  simp [n0.ne']

/-- the checks that do not depend on the weights -/
structure Base (n : ℕ) (es : List Edge) (M : List T3) (ch : List (ℕ × ℕ × List ℕ)) (Lo : T3 → Bool) : Prop where
  pos : 0 < n
  corners : ∀ e ∈ es, cornerOk e.c1 = true ∧ cornerOk e.c2 = true
  wide : ∀ e ∈ es, (Lo (tri e.c1) = false → wideOk e.c1 = true) ∧ (Lo (tri e.c2) = false → wideOk e.c2 = true)
  twin : ∀ e ∈ es, twin e = true
  perm : (es.flatMap fun e => [tri e.c1, tri e.c2]).Perm (M.flatMap rot3)
  chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm (M.flatMap rot3)
  short : ∀ c ∈ ch, 2 * (c.2.2.length + 1) + ((arcs c.2.1 c.2.1 c.2.2).filter fun p => Lo (c.1, p)).length ≤ 12

/-- two configurations with the same oriented faces, inside the boxes of the corners (`Pair` without the condition on the contacts) -/
structure Two (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (es : List Edge) (M : List T3) : Prop where
  nX : ∀ i, ‖X i‖ = 1
  nY : ∀ i, ‖Y i‖ = 1
  oX : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (X f.1) (X f.2.1) (X f.2.2)
  oY : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (Y f.1) (Y f.2.1) (Y f.2.2)
  val : ∀ e ∈ es, Val Con X Y e.c1 ∧ Val Con X Y e.c2
  symm : ∀ i j, Con i j = Con j i

section main
variable {n : ℕ} {es : List Edge} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {Lo : T3 → Bool} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

/-- both configurations have the angle sums `2π` -/
theorem Base.angles (c : Base n es M ch Lo) (p : Two Con X Y es M) {Z : ℕ → V} (hZ : Z = X ∨ Z = Y) (w : ℕ → ℝ) :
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

theorem Base.good (c : Base n es M ch Lo) (p : Two Con X Y es M) (leg : Bool) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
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
theorem Base.relation (c : Base n es M ch Lo) (p : Two Con X Y es M) (w : ℕ → ℝ) :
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

/-! ## cells of the present state -/

theorem mvt_sound {x d : Iv} {r e s : ℝ} {t0 t1 n : ℕ} (hr : In x r) (he : In d e) (hn : 0 < n) (s0 : (t0 : ℝ) ≤ s * n) (s1 : s * n ≤ t1) :
    In (mvt x d t0 t1 n) (r + s * e) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn' : (n : Int) ≠ 0 := by omega
  have h1 : (mn (t0 * d.lo) (t1 * d.lo) / (n:Int)) * n ≤ mn (t0 * d.lo) (t1 * d.lo) := Int.ediv_mul_le _ hn'
  have h2 : (-(mx (t0 * d.hi) (t1 * d.hi)) / (n:Int)) * n ≤ -(mx (t0 * d.hi) (t1 * d.hi)) := Int.ediv_mul_le _ hn'
  have a := mn_le (t0 * d.lo) (t1 * d.lo)
  have b := le_mx (t0 * d.hi) (t1 * d.hi)
  have a1 : ((mn (t0 * d.lo) (t1 * d.lo) : Int) : ℝ) ≤ t0 * d.lo := by exact_mod_cast a.1
  have a2 : ((mn (t0 * d.lo) (t1 * d.lo) : Int) : ℝ) ≤ t1 * d.lo := by exact_mod_cast a.2
  have b1 : (t0 * d.hi : ℝ) ≤ (mx (t0 * d.hi) (t1 * d.hi) : Int) := by exact_mod_cast b.1
  have b2 : (t1 * d.hi : ℝ) ≤ (mx (t0 * d.hi) (t1 * d.hi) : Int) := by exact_mod_cast b.2
  have h1' : ((mn (t0 * d.lo) (t1 * d.lo) / (n:Int) : Int) : ℝ) * n ≤ (mn (t0 * d.lo) (t1 * d.lo) : Int) := by exact_mod_cast h1
  have h2' : ((-(mx (t0 * d.hi) (t1 * d.hi)) / (n:Int) : Int) : ℝ) * n ≤ -((mx (t0 * d.hi) (t1 * d.hi) : Int) : ℝ) := by exact_mod_cast h2
  have sn : 0 ≤ s * n := (Nat.cast_nonneg t0).trans s0
  have lo : ((mn (t0 * d.lo) (t1 * d.lo) : Int) : ℝ) ≤ s * n * (e * u) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he.1 sn)
    rcases le_total 0 (d.lo : ℝ) with h | h
    · exact a1.trans (mul_le_mul_of_nonneg_right s0 h)
    · exact a2.trans (mul_le_mul_of_nonpos_right s1 h)
  have hi : s * n * (e * u) ≤ ((mx (t0 * d.hi) (t1 * d.hi) : Int) : ℝ) := by
    refine (mul_le_mul_of_nonneg_left he.2 sn).trans ?_
    rcases le_total 0 (d.hi : ℝ) with h | h
    · exact (mul_le_mul_of_nonneg_right s1 h).trans b2
    · exact (mul_le_mul_of_nonpos_right s0 h).trans b1
  unfold In mvt
  push_cast
  constructor
  · have : ((mn (t0 * d.lo) (t1 * d.lo) / (n:Int) : Int) : ℝ) ≤ s * e * u := le_of_mul_le_mul_right (by linarith only [h1', lo]) n0
    linarith only [this, hr.1]
  · have : ((-(mx (t0 * d.hi) (t1 * d.hi)) / (n:Int) : Int) : ℝ) ≤ -(s * e * u) := le_of_mul_le_mul_right (by linarith only [h2', hi]) n0
    linarith only [this, hr.2]

section state
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}

theorem mvs_sound {x d : Iv} {i j : ℕ} {leg : Bool} {s : ℝ} {l n : ℕ} (hr : In x (ip X i j)) (he : In d (del X Y i j)) (hn : 0 < n) (s0 : (l : ℝ) ≤ s * n) (s1 : s * n ≤ (l + 1 : ℕ)) :
    In (mvs leg (Con i j) x d l n) (pth Con X Y leg s i j) := by
  unfold pth mvs
  cases leg <;> cases h : Con i j
  · simpa using mvt_sound hr he hn s0 s1
  · simpa using hr
  · simp only [Bool.false_eq_true, if_false, if_true, one_mul]
    unfold In
    push_cast
    rw [add_mul]
    exact ⟨add_le_add hr.1 he.1, add_le_add hr.2 he.2⟩
  · simpa using mvt_sound hr he hn s0 s1

/-- the present state is right for the three edges of a corner -/
structure Now (X Y : ℕ → V) (t : Tm) (st : List Iv) : Prop where
  x : In (st.getD t.ix ⟨0, 0⟩) (del X Y t.k.b t.k.c)
  y : In (st.getD t.iy ⟨0, 0⟩) (del X Y t.k.a t.k.b)
  z : In (st.getD t.iz ⟨0, 0⟩) (del X Y t.k.a t.k.c)

theorem cellT_sound {t : Tm} {st : List Iv} (v : Val Con X Y t.k) (w : Now X Y t st) {l n : ℕ} (hn : 0 < n) (ok : cellTOk t st l n = true) {s : ℝ}
    (s0 : (l : ℝ) ≤ s * n) (s1 : s * n ≤ (l + 1 : ℕ)) (m W : ℕ) :
    ((rowT m W (cellT t st l n)).lo : ℝ) ≤ Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con t.k.b t.k.c) s) (tri t.k) * u ^ 2 ∧
    Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con t.k.b t.k.c) s) (tri t.k) * u ^ 2 ≤ (rowT m W (cellT t st l n)).hi := by
  have a1 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.x w.x hn s0 s1
  have a2 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.y w.y hn s0 s1
  have a3 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.z w.z hn s0 s1
  unfold cellTOk at ok
  rw [v.kx, v.ky, v.kz] at ok
  have h := cell_sound (wt m W t.k.a) (wt m W t.k.b) (wt m W t.k.c) (na := t.k.a) (nb := t.k.b) (nc := t.k.c) ok a1 a2 a3
  unfold rowT cellT mkCell
  unfold cellT mkCell at h
  rw [v.kx, v.ky, v.kz] at h ⊢
  exact h.2

theorem coef_sound {e : Tm × Tm} {st : List Iv} (v1 : Val Con X Y e.1.k) (v2 : Val Con X Y e.2.k) (w1 : Now X Y e.1 st) (w2 : Now X Y e.2 st) {n : ℕ} (hn : 0 < n)
    {ξ : Bool → ℕ → ℝ} (hξ : ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) (m W : ℕ) :
    ∀ l ≤ n, coefOk st e n l = true →
    ((coef m W st e n l).lo : ℝ) ≤ (∑ j ∈ Finset.range l, (Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * u ^ 2 ∧
      (∑ j ∈ Finset.range l, (Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * u ^ 2 ≤ (coef m W st e n l).hi := by
  intro l
  induction l with
  | zero => intro _ _; simp [coef]
  | succ l ih =>
    intro hl ok
    simp only [coefOk, Bool.and_eq_true] at ok
    obtain ⟨i1, i2⟩ := ih (by omega) ok.2
    obtain ⟨x0, x1, _⟩ := hξ (Con e.1.k.b e.1.k.c) l (by omega)
    obtain ⟨y0, y1, _⟩ := hξ (Con e.2.k.b e.2.k.c) l (by omega)
    obtain ⟨a1, a2⟩ := cellT_sound v1 w1 hn ok.1.1 x0 x1 m W
    obtain ⟨b1, b2⟩ := cellT_sound v2 w2 hn ok.1.2 y0 y1 m W
    rw [Finset.sum_range_succ, add_mul, add_mul]
    simp only [coef, iadd]
    push_cast
    constructor
    · linarith only [a1, b1, i1]
    · linarith only [a2, b2, i2]

theorem total2_sound {α : Type} (f : α → Iv × Iv) (J δ : α → ℝ) : ∀ l : List α, (∀ a ∈ l, ((f a).1.lo : ℝ) ≤ J a * u ^ 2 ∧ J a * u ^ 2 ≤ (f a).1.hi) → (∀ a ∈ l, In (f a).2 (δ a)) →
    (((total2 (l.map f)).lo : ℝ) ≤ (l.map fun a => J a * δ a).sum * u ^ 3 ∧ (l.map fun a => J a * δ a).sum * u ^ 3 ≤ (total2 (l.map f)).hi) ∧
    ∀ a ∈ l, ((total2 (l.map f)).lo : ℝ) - (imul (f a).1 (f a).2).lo + J a * δ a * u ^ 3 ≤ (l.map fun a => J a * δ a).sum * u ^ 3 ∧
      (l.map fun a => J a * δ a).sum * u ^ 3 ≤ ((total2 (l.map f)).hi : ℝ) - (imul (f a).1 (f a).2).hi + J a * δ a * u ^ 3
  | [], _, _ => by simp [total2]
  | b :: l, h1, h2 => by
    obtain ⟨⟨i1, i2⟩, i3⟩ := total2_sound f J δ l (fun a ha => h1 a (List.mem_cons_of_mem _ ha)) fun a ha => h2 a (List.mem_cons_of_mem _ ha)
    have q := imul_sound (h1 b List.mem_cons_self) (h2 b List.mem_cons_self)
    have e : J b * u ^ 2 * (δ b * u) = J b * δ b * u ^ 3 := by ring
    rw [e] at q
    simp only [List.map_cons, List.sum_cons, total2, iadd, add_mul]
    push_cast
    refine ⟨⟨by linarith only [i1, q.1], by linarith only [i2, q.2]⟩, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨by linarith only [i1], by linarith only [i2]⟩
    · obtain ⟨g1, g2⟩ := i3 a ha
      exact ⟨by linarith only [g1, q.1], by linarith only [g2, q.2]⟩

theorem shrink_sound {S J d d' : Iv} (ok : shrink S J d d' = true) {j x : ℝ} (hj : (J.lo : ℝ) ≤ j * u ^ 2 ∧ j * u ^ 2 ≤ J.hi) (hx : In d x)
    (h1 : (S.lo : ℝ) - (imul J d).lo + j * x * u ^ 3 ≤ 0) (h2 : (0:ℝ) ≤ (S.hi : ℝ) - (imul J d).hi + j * x * u ^ 3) : In d' x := by
  have e : j * u ^ 2 * (x * u) = j * x * u ^ 3 := by ring
  unfold shrink at ok
  simp only [Bool.and_eq_true, Bool.or_eq_true, lt_iff, le_iff] at ok
  obtain ⟨a, b⟩ := ok
  constructor
  · by_contra! n
    have q := imul_sound (b := ⟨d.lo, d'.lo⟩) hj ⟨hx.1, n.le⟩
    rw [e] at q
    rcases b with (b | b) | b
    · have : (d'.lo : ℝ) ≤ d.lo := by exact_mod_cast b
      linarith only [this, hx.1, n]
    · have : (0:ℝ) < (imul J ⟨d.lo, d'.lo⟩).lo + (S.lo - (imul J d).lo) := by exact_mod_cast b
      linarith only [this, h1, q.1]
    · have : ((imul J ⟨d.lo, d'.lo⟩).hi : ℝ) + (S.hi - (imul J d).hi) < 0 := by exact_mod_cast b
      linarith only [this, h2, q.2]
  · by_contra! n
    have q := imul_sound (b := ⟨d'.hi, d.hi⟩) hj ⟨n.le, hx.2⟩
    rw [e] at q
    rcases a with (b | b) | b
    · have : (d.hi : ℝ) ≤ d'.hi := by exact_mod_cast b
      linarith only [this, hx.2, n]
    · have : (0:ℝ) < (imul J ⟨d'.hi, d.hi⟩).lo + (S.lo - (imul J d).lo) := by exact_mod_cast b
      linarith only [this, h1, q.1]
    · have : ((imul J ⟨d'.hi, d.hi⟩).hi : ℝ) + (S.hi - (imul J d).hi) < 0 := by exact_mod_cast b
      linarith only [this, h2, q.2]

theorem shrinks_sound {α : Type} {S : Iv} {f : α → Iv × Iv} {J δ : α → ℝ} : ∀ (l : List α) (st : List Iv), shrinks S (l.map f) st = true →
    (∀ a ∈ l, ((f a).1.lo : ℝ) ≤ J a * u ^ 2 ∧ J a * u ^ 2 ≤ (f a).1.hi) → (∀ a ∈ l, In (f a).2 (δ a)) →
    (∀ a ∈ l, (S.lo : ℝ) - (imul (f a).1 (f a).2).lo + J a * δ a * u ^ 3 ≤ 0 ∧ (0:ℝ) ≤ (S.hi : ℝ) - (imul (f a).1 (f a).2).hi + J a * δ a * u ^ 3) →
    List.Forall₂ (fun a d => In d (δ a)) l st
  | [], [], _, _, _, _ => List.Forall₂.nil
  | [], _ :: _, h, _, _, _ => by simp [shrinks] at h
  | _ :: _, [], h, _, _, _ => by simp [shrinks] at h
  | a :: l, d :: st, h, h1, h2, h3 => by
    simp only [List.map_cons, shrinks, Bool.and_eq_true] at h
    have m := List.mem_cons_self (a := a) (l := l)
    exact List.Forall₂.cons (shrink_sound h.1 (h1 a m) (h2 a m) (h3 a m).1 (h3 a m).2)
      (shrinks_sound l st h.2 (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) fun b hb => h3 b (List.mem_cons_of_mem _ hb))
end state

/-! ## the tree -/

/-- the state `st` is right for the edges `E` -/
def Rt (X Y : ℕ → V) (E : List (ℕ × ℕ)) (st : List Iv) : Prop := List.Forall₂ (fun e d => In d (del X Y e.1 e.2)) E st

theorem Rt.get {X Y : ℕ → V} : ∀ {E : List (ℕ × ℕ)} {st : List Iv}, Rt X Y E st → ∀ n < E.length,
    In (st.getD n ⟨0, 0⟩) (del X Y (E.getD n (0, 0)).1 (E.getD n (0, 0)).2)
  | _, _, .nil, n, h => by simp at h
  | _, _, .cons a l, 0, _ => by simpa using a
  | _, _, .cons a l, n + 1, h => by
    have := Rt.get l n (by simpa using h)
    simpa using this

theorem Rt.setHi {X Y : ℕ → V} {s : Int} : ∀ {E : List (ℕ × ℕ)} {st : List Iv} {i : ℕ}, Rt X Y E st →
    (i < E.length → del X Y (E.getD i (0, 0)).1 (E.getD i (0, 0)).2 * u ≤ s) → Rt X Y E (setHi st i s)
  | _, _, _, .nil, _ => .nil
  | _, _, 0, .cons a l, h => .cons ⟨a.1, by simpa using h (by simp)⟩ l
  | _, _, i + 1, .cons a l, h => .cons a (Rt.setHi l fun k => by simpa using h (by simpa using k))

theorem Rt.setLo {X Y : ℕ → V} {s : Int} : ∀ {E : List (ℕ × ℕ)} {st : List Iv} {i : ℕ}, Rt X Y E st →
    (i < E.length → (s : ℝ) ≤ del X Y (E.getD i (0, 0)).1 (E.getD i (0, 0)).2 * u) → Rt X Y E (setLo st i s)
  | _, _, _, .nil, _ => .nil
  | _, _, 0, .cons a l, h => .cons ⟨by simpa using h (by simp), a.2⟩ l
  | _, _, i + 1, .cons a l, h => .cons a (Rt.setLo l fun k => by simpa using h (by simpa using k))

/-- **The tree**: some state at a leaf is right and passes the final test. -/
theorem Tree.sound {X Y : ℕ → V} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} {m : ℕ} {fin : List Iv → Bool}
    (step : ∀ (W n : ℕ) (st st' : List Iv), 0 < n → Rt X Y E st → (∀ e ∈ es, coefOk st e n n = true) →
      shrinks (total2 (coefs m W n st es)) (coefs m W n st es) st' = true → Rt X Y E st') :
    ∀ (t : Tree) (st : List Iv), t.ok m es fin st = true → Rt X Y E st → ∃ st', fin st' = true ∧ Rt X Y E st'
  | .done, st, h, r => ⟨st, h, r⟩
  | .none i, st, h, r => by
    unfold Tree.ok at h
    rw [lt_iff] at h
    exfalso
    by_cases k : i < E.length
    · have q := r.get i k
      have : ((st.getD i ⟨0, 0⟩).hi : ℝ) < (st.getD i ⟨0, 0⟩).lo := by exact_mod_cast h
      linarith only [this, q.1, q.2]
    · have e : st.length = E.length := (List.Forall₂.length_eq r).symm
      rw [List.getD_eq_default _ _ (by omega)] at h
      exact absurd h (lt_irrefl _)
  | .row W n st' t, st, h, r => by
    unfold Tree.ok at h
    simp only [Bool.and_eq_true, Nat.blt_eq, all_iff] at h
    obtain ⟨⟨⟨n0, a⟩, b⟩, c⟩ := h
    exact Tree.sound step t st' c (step W n st st' n0 r a b)
  | .cut i s t1 t2, st, h, r => by
    unfold Tree.ok at h
    rw [Bool.and_eq_true] at h
    rcases le_total (del X Y (E.getD i (0, 0)).1 (E.getD i (0, 0)).2 * u) (s : ℝ) with q | q
    · exact Tree.sound step t1 _ h.1 (r.setHi fun _ => q)
    · exact Tree.sound step t2 _ h.2 (r.setLo fun _ => q)

/-- where the numbers of the edges of a corner point to -/
structure Tm.At (E : List (ℕ × ℕ)) (t : Tm) : Prop where
  x : t.ix < E.length ∧ has t.k.b t.k.c [E.getD t.ix (0, 0)] = true
  y : t.iy < E.length ∧ has t.k.a t.k.b [E.getD t.iy (0, 0)] = true
  z : t.iz < E.length ∧ has t.k.a t.k.c [E.getD t.iz (0, 0)] = true

theorem del_has {X Y : ℕ → V} {i j : ℕ} {e : ℕ × ℕ} (h : has i j [e] = true) : del X Y e.1 e.2 = del X Y i j := by
  rcases has_iff.mp h with h | h <;> rw [List.mem_singleton] at h <;> subst h
  · rfl
  · exact del_comm X Y _ _

theorem Tm.At.now {X Y : ℕ → V} {E : List (ℕ × ℕ)} {t : Tm} (a : t.At E) {st : List Iv} (r : Rt X Y E st) : Now X Y t st :=
  ⟨del_has (X := X) (Y := Y) a.x.2 ▸ r.get _ a.x.1, del_has (X := X) (Y := Y) a.y.2 ▸ r.get _ a.y.1, del_has (X := X) (Y := Y) a.z.2 ▸ r.get _ a.z.1⟩

/-- one contraction step -/
theorem step_sound {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} {m : ℕ}
    (idx : es.map (fun e => e.1.ix) = List.range E.length) (at' : ∀ e ∈ es, e.1.At E ∧ e.2.At E) (val : ∀ e ∈ es, Val Con X Y e.1.k ∧ Val Con X Y e.2.k)
    (rel : ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg w (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c).sum = 0)
    (W n : ℕ) (st st' : List Iv) (n0 : 0 < n) (r : Rt X Y E st) (ok : ∀ e ∈ es, coefOk st e n n = true)
    (sh : shrinks (total2 (coefs m W n st es)) (coefs m W n st es) st' = true) : Rt X Y E st' := by
  obtain ⟨ξ, hξ, zero⟩ := rel (fun i => (wt m W i : ℝ)) n n0
  let f (e : Tm × Tm) : Iv × Iv := (coef m W st e n n, st.getD e.1.ix ⟨0, 0⟩)
  let J (e : Tm × Tm) : ℝ := ∑ j ∈ Finset.range n, (Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (fun i => (wt m W i : ℝ)) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))
  let δ (e : Tm × Tm) : ℝ := del X Y e.1.k.b e.1.k.c
  have h1 : ∀ e ∈ es, ((f e).1.lo : ℝ) ≤ J e * u ^ 2 ∧ J e * u ^ 2 ≤ (f e).1.hi := fun e he =>
    coef_sound (val e he).1 (val e he).2 ((at' e he).1.now r) ((at' e he).2.now r) n0 hξ m W n le_rfl (ok e he)
  have h2 : ∀ e ∈ es, In (f e).2 (δ e) := fun e he => ((at' e he).1.now r).x
  have zero' : (es.map fun e => J e * δ e).sum = 0 := zero
  obtain ⟨-, h3⟩ := total2_sound f J δ es h1 h2
  rw [zero', zero_mul] at h3
  have q := shrinks_sound es st' sh h1 h2 h3
  -- from the edges of the list to the numbering
  have len : es.length = E.length := by simpa using congrArg List.length idx
  refine List.forall₂_iff_get.mpr ⟨by rw [← len]; exact q.length_eq, fun i hi hi' => ?_⟩
  have i0 : i < es.length := by omega
  have w := (List.forall₂_iff_get.mp q).2 i i0 hi'
  have ix : (es.get ⟨i, i0⟩).1.ix = i := by
    have := congrArg (fun l => l[i]?) idx
    simpa [i0, hi] using this
  have a := (at' _ (List.get_mem es ⟨i, i0⟩)).1.x
  have e := del_has (X := X) (Y := Y) a.2
  rw [ix, List.getD_eq_getElem _ _ hi] at e
  have e' : del X Y (E.get ⟨i, hi⟩).1 (E.get ⟨i, hi⟩).2 = δ (es.get ⟨i, i0⟩) := e
  rw [e']
  exact w

/-- a state from the first corners of the edges -/
theorem Rt.of_corners {X Y : ℕ → V} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} (idx : es.map (fun e => e.1.ix) = List.range E.length) (at' : ∀ e ∈ es, e.1.At E)
    {st : List Iv} (len : st.length = E.length) (h : ∀ e ∈ es, In (st.getD e.1.ix ⟨0, 0⟩) (del X Y e.1.k.b e.1.k.c)) : Rt X Y E st := by
  have le : es.length = E.length := by simpa using congrArg List.length idx
  refine List.forall₂_iff_get.mpr ⟨len.symm, fun i hi hi' => ?_⟩
  have i0 : i < es.length := by omega
  have ix : (es.get ⟨i, i0⟩).1.ix = i := by
    have := congrArg (fun l => l[i]?) idx
    simpa [i0, hi] using this
  have m := List.get_mem es ⟨i, i0⟩
  have w := h _ m
  have e := del_has (X := X) (Y := Y) (at' _ m).x.2
  rw [ix, List.getD_eq_getElem _ _ hi] at e
  rw [ix, List.getD_eq_getElem _ _ hi', ← e] at w
  exact w

/-- the last state lies in the neighbourhood of the final certificate -/
theorem fin_sound {D : Inst} (q0 : 0 < D.q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) :
    ∀ (E : List (Fin D.N × Fin D.N)) (st : List Iv), D.finOk (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) st = true →
      Rt (ex X) (ex Y) (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) st →
      ∀ e ∈ E, |⟪Y e.1, Y e.2⟫ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24| ≤ (D.size e.1 e.2 : ℝ) / D.q
  | [], _, _, _, e, he => by simp at he
  | a :: E, [], h, _, _, _ => by simp [Inst.finOk] at h
  | a :: E, d :: st, h, r, e, he => by
    simp only [List.map_cons, Inst.finOk, Bool.and_eq_true] at h
    cases r with
    | cons r1 r2 =>
    rcases List.mem_cons.mp he with rfl | he
    · have k := fits_sound h.1
      have g := abs_le.mp (gr_sound hT hX e.1 e.2)
      have r1' : (d.lo : ℝ) ≤ (⟪Y e.1, Y e.2⟫ - ⟪X e.1, X e.2⟫) * u ∧ (⟪Y e.1, Y e.2⟫ - ⟪X e.1, X e.2⟫) * u ≤ d.hi := by
        have := r1
        unfold In Loc.K.del ip at this
        simpa only [ex_val] using this
      have qp : (0:ℝ) < D.q := by exact_mod_cast q0
      generalize (D.size e.1 e.2 : ℝ) = S at *
      generalize ⟪Y e.1, Y e.2⟫ = y at *
      generalize ⟪X e.1, X e.2⟫ = x at *
      generalize (gr D.T e.1 e.2 : ℝ) / 10 ^ 24 = t at *
      have w : (0:ℝ) < D.q * 1000000000000 := by positivity
      have up : (0:ℝ) < u := by unfold u; norm_num
      have a1 : -(S * 1000000000000 - 61 * D.q) ≤ (y - x) * (D.q * 1000000000000) := by
        refine le_of_mul_le_mul_right ?_ up
        calc _ ≤ (d.lo : ℝ) * (D.q * 1000000000000) := k.1
          _ ≤ (y - x) * u * (D.q * 1000000000000) := mul_le_mul_of_nonneg_right r1'.1 w.le
          _ = _ := by ring
      have a2 : (y - x) * (D.q * 1000000000000) ≤ S * 1000000000000 - 61 * D.q := by
        refine le_of_mul_le_mul_right ?_ up
        calc _ = (y - x) * u * (D.q * 1000000000000) := by ring
          _ ≤ d.hi * (D.q * 1000000000000) := mul_le_mul_of_nonneg_right r1'.2 w.le
          _ ≤ _ := k.2
      have g1 := mul_le_mul_of_nonneg_right g.1 w.le
      have g2 := mul_le_mul_of_nonneg_right g.2 w.le
      have c0 : (61 / 10 ^ 12 : ℝ) * (D.q * 1000000000000) = 61 * D.q := by ring
      rw [abs_le, ← neg_div, div_le_iff₀ qp, le_div_iff₀ qp]
      constructor <;> nlinarith only [a1, a2, g1, g2, c0]
    · exact fin_sound q0 hX hT E st h.2 r2 e he

/-- **Local uniqueness in the larger neighbourhood.** -/
theorem Inst.unique_tree {N : ℕ} (D : Inst) (H : Grow) (h1 : D.ok1 = true) (h2 : D.ok2 = true) (h3 : D.ok3 = true) (g1 : D.growOk1 H = true) (g2 : D.growOk2 H = true) (hN : D.N = N)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del : ℝ} (hdel : del = (H.p : ℝ) / H.q)
    {c : ℝ} {X : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j) :
    SUnique c X E M p del := by
  subst hN
  intro Y hY near
  obtain ⟨n1, s, hs, n2⟩ := near
  have q0 : 0 < D.q := by
    have := h2
    simp only [Inst.ok2, Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1.1.1.2
  have h3' := h3
  simp only [Inst.ok3, Bool.and_eq_true, all_iff, Nat.ble_eq] at h3'
  obtain ⟨⟨⟨⟨⟨-, chains⟩, short⟩, pos⟩, -⟩, -⟩ := h3'
  simp only [Inst.growOk1, Bool.and_eq_true, Nat.blt_eq, all_iff, Nat.beq_eq, decide_eq_true_eq] at g1
  obtain ⟨⟨⟨⟨Hq, tm⟩, perm⟩, idx⟩, len⟩ := g1
  have mM (f : N3) (h : f ∈ D.M) : ∃ g ∈ M, f = ((g.1 : ℕ), (g.2.1 : ℕ), (g.2.2 : ℕ)) := by
    rw [← hM] at h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    exact ⟨g, hg, e.symm⟩
  have oX : ∀ f ∈ M, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have q := pos _ m
    dsimp only at q
    rw [one_mul]
    exact dt_sound (T := D.T) hT hX f.1 f.2.1 f.2.2 q
  let Con (i j : ℕ) : Bool := has i j D.C && has i j D.E
  -- an edge of the hull, with its two numbers
  have pt (i j : ℕ) (h : has i j D.E = true) : ∃ a b : Fin D.N, (a : ℕ) = i ∧ (b : ℕ) = j ∧ |⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24| ≤ (H.p : ℝ) / H.q := by
    rw [← hE, has_iff] at h
    rcases h with h | h <;> obtain ⟨e, he, hh⟩ := List.mem_map.mp h <;> rw [Prod.ext_iff] at hh <;> obtain ⟨rfl, rfl⟩ := hh
    · exact ⟨_, _, rfl, rfl, by rw [← hp, ← hdel]; exact n1 e he⟩
    · refine ⟨_, _, rfl, rfl, ?_⟩
      have := n1 e he
      rw [hp, hdel, real_inner_comm, gr_comm] at this
      exact this
  have side (i j n : ℕ) (x d : Iv) (k : Bool)
      (h : (has i j [D.E.getD n (0, 0)] && Nat.blt n D.E.length && (k == has i j D.C) && nearOk D.T i j x && shiftOk H.p H.q k d
        && le (H.start.getD n ⟨0, 0⟩).lo d.lo && le d.hi (H.start.getD n ⟨0, 0⟩).hi) = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = Con i j ∧ (n < D.E.length ∧ has i j [D.E.getD n (0, 0)] = true) ∧
        In (H.start.getD n ⟨0, 0⟩) (Loc.K.del (ex X) (ex Y) i j) := by
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq, le_iff] at h
    obtain ⟨⟨⟨⟨⟨⟨e, l⟩, hk⟩, a⟩, b⟩, i1⟩, i2⟩ := h
    have he : has i j D.E = true := by
      rw [has_iff, List.mem_singleton, List.mem_singleton] at e
      rw [List.getD_eq_getElem _ _ l] at e
      refine has_iff.mpr ?_
      rcases e with e | e
      · exact Or.inl (by rw [e]; exact List.getElem_mem l)
      · exact Or.inr (by rw [e]; exact List.getElem_mem l)
    obtain ⟨a', b', rfl, rfl, w⟩ := pt i j he
    have dd : In d (Loc.K.del (ex X) (ex Y) a' b') := by
      unfold Loc.K.del ip
      rw [ex_val, ex_val, ex_val, ex_val]
      refine shift_sound Hq b ?_ fun e => ?_
      · have g := abs_le.mp (gr_sound hT hX a' b')
        have w' := abs_le.mp w
        exact abs_le.mpr ⟨by linarith [g.1, g.2, w'.1, w'.2], by linarith [g.1, g.2, w'.1, w'.2]⟩
      · exact sub_nonpos.mpr (con_le hC hY a' b' (by rw [← hk]; exact e))
    have xx : In x (ip (ex X) a' b') := by
      unfold ip; rw [ex_val, ex_val]; exact near_sound hT hX a' b' a
    have i1' : ((H.start.getD n ⟨0, 0⟩).lo : ℝ) ≤ d.lo := by exact_mod_cast i1
    have i2' : (d.hi : ℝ) ≤ (H.start.getD n ⟨0, 0⟩).hi := by exact_mod_cast i2
    exact ⟨xx, dd, by simp only [Con, he, Bool.and_true]; exact hk, ⟨l, e⟩, i1'.trans dd.1, dd.2.trans i2'⟩
  have cv (t : Tm) (h : D.tmOk H t = true) : Val Con (ex X) (ex Y) t.k ∧ cornerOk t.k = true ∧ (D.loose.elem (tri t.k) = false → wideOk t.k = true) ∧ t.At D.E ∧
      In (H.start.getD t.ix ⟨0, 0⟩) (Loc.K.del (ex X) (ex Y) t.k.b t.k.c) := by
    unfold Inst.tmOk at h
    dsimp only at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ _ a
    have b' := side _ _ _ _ _ _ b
    have c' := side _ _ _ _ _ _ c
    refine ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2.1, b'.2.2.1, c'.2.2.1⟩, d, fun lo => ?_, ⟨a'.2.2.2.1, b'.2.2.2.1, c'.2.2.2.1⟩, a'.2.2.2.2⟩
    have lo' : D.loose.elem (t.k.a, t.k.b, t.k.c) = false := lo
    rw [lo', Bool.or_false] at w; exact w
  let ed (e : Tm × Tm) : Edge := ⟨0, e.1.k, e.2.k⟩
  have sy : ∀ i j, Con i j = Con j i := fun i j => by simp only [Con]; rw [has_comm i j, has_comm i j]
  have ck (n : ℕ) (n0 : 0 < n) : Base n (H.es.map ed) D.M D.chains (fun f => D.loose.elem f) := by
    refine ⟨n0, fun e he => ?_, fun e he => ?_, fun e he => ?_, ?_, ?_, fun c hc => by have := short c hc; rw [arc_eq] at this; exact this⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.1, (cv _ (tm e' he').1.1.2).2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      exact ⟨(cv _ (tm e' he').1.1.1).2.2.1, (cv _ (tm e' he').1.1.2).2.2.1⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have t := tm e' he'
      unfold K.twin
      simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, ed]
      refine ⟨⟨t.1.2, t.2⟩, ?_⟩
      rw [(cv _ t.1.1.1).1.kx, (cv _ t.1.1.2).1.kx, t.1.2, t.2]
      exact sy _ _
    · rw [List.flatMap_map]; exact List.isPerm_iff.mp perm
    · have := List.isPerm_iff.mp chains
      simp only [arc_eq] at this
      exact this
  have sgn {Z : Fin D.N → V} {t : ℝ} (h : ∀ f ∈ M, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ D.M, 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mM f hf
    simp only [ex_val]
    exact h g hg
  have pr : Two Con (ex X) (ex Y) (H.es.map ed) D.M := by
    refine ⟨ex_unit hX, ex_unit hY.1, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => ?_, sy⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨(cv _ (tm e' he').1.1.1).1, (cv _ (tm e' he').1.1.2).1⟩
  have rel (w : ℕ → ℝ) (n : ℕ) (n0 : 0 < n) := (ck n n0).relation pr w
  simp only [List.map_map] at rel
  have step := step_sound (m := H.m) idx (fun e he => ⟨(cv _ (tm e he).1.1.1).2.2.2.1, (cv _ (tm e he).1.1.2).2.2.2.1⟩)
    (fun e he => ⟨(cv _ (tm e he).1.1.1).1, (cv _ (tm e he).1.1.2).1⟩) rel
  have start : Rt (ex X) (ex Y) D.E H.start :=
    Rt.of_corners idx (fun e he => (cv _ (tm e he).1.1.1).2.2.2.1) len fun e he => (cv _ (tm e he).1.1.1).2.2.2.2
  obtain ⟨st, f, r⟩ := Tree.sound step H.tree H.start g2 start
  rw [← hE] at f r
  obtain ⟨R, h⟩ := D.map h1 h2 h3 hM hX hT hC hY (by rw [← hE]; exact Inst.Kn.of_list (fin_sound q0 hX hT E st f r)) hs n2
  exact ⟨R, Equiv.refl _, h⟩

end Tammes.Loc.K

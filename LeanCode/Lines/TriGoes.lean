import Lines.TriRoot
import Lines.TriPerm

/-! # `Goes` from a tree of states

`SysG G x`: the products `x` satisfy the angle sums on the triangles of `G`. `sys_box`: this holds for the products of `n` lines with the orientation of the map, if they lie in a box with `fourOk`.
`Shut`: the statement for a box. `shut_walk`: from a walk. Leaves: `shut_goes` (a region with `Goes`), `shut_unique` (the neighbourhood of the local theorem), or `Shut` of a tree in another module.
`goes_of_shut`: the form that the certificates use. `none_of_shut`: with an extra hypothesis `Q` on the lines and any conclusion. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set Real
open scoped RealInnerProductSpace

/-! ## the angle sums -/

/-- the products `x` satisfy all angle sums (`t.x = b c`, `t.y = c a`, `t.z = a b`) -/
def SysG (G : Geo) (x : ℕ → ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (G.T.map fun t => gT (w t.a) (w t.b) (w t.c) (x t.x) (x t.y) (x t.z)).sum = 2 * π * ((List.range G.n).map w).sum

def sgn (b : Bool) : ℤ := if b then 1 else -1
/-- the triangles with their labels -/
def mkT : List T3 → List Tr → List Trl
  | f :: l, t :: m => ⟨f, ⟨t.a, t.b, t.c, t.x, t.y, t.z⟩, sgn t.f, sgn t.g, sgn t.h⟩ :: mkT l m
  | _, _ => []

theorem mkT_t : ∀ {l : List T3} {m : List Tr}, l.length = m.length → (mkT l m).map Trl.t = l
  | [], [], _ => rfl
  | _ :: l, _ :: m, h => by simp [mkT, mkT_t (l := l) (m := m) (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
theorem mkT_map {α : Type*} (φ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) : ∀ {l : List T3} {m : List Tr}, l.length = m.length →
    ((mkT l m).map fun T => φ T.f.a T.f.b T.f.c T.f.e1 T.f.e2 T.f.e3) = m.map fun t => φ t.a t.b t.c t.x t.y t.z
  | [], [], _ => rfl
  | _ :: l, _ :: m, h => by simp [mkT, mkT_map φ (l := l) (m := m) (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- **the check of a map**, once for every map. `ch`: for each label below `2 n` the cyclic list of its neighbours; `E`: the labels of the edges; `half`: one triangle of each antipodal pair -/
def mapOk (n : ℕ) (G : Geo) (ch : List (ℕ × ℕ × List ℕ)) (E : List (ℕ × ℕ)) (half : List T3) : Bool :=
  Nat.beq G.n n && Nat.beq half.length G.T.length && (mkT half G.T).all (trOk n fun e => E.getD e (0, 0))
    && E.all (fun e => Nat.blt e.1 (n + n) && Nat.blt e.2 (n + n) && !Nat.beq e.1 e.2) && permN (ch.map fun c => c.1) (List.range (n + n))
    && permT (n + n) (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)) ((half ++ half.map (mateT (LocK.mate n))).flatMap rot3)

theorem angle_comm (x y z : ℝ) : angle x z y = angle x y z := by unfold angle; rw [mul_comm z y, mul_comm (1 - z ^ 2)]

theorem gT_add (a b c a' b' c' p q r : ℝ) : gT (a + a') (b + b') (c + c') p q r = gT a b c p q r + gT a' b' c' p q r := by unfold gT; ring

/-- any weights on the antipodal triangles -/
theorem Rw_mates {w : ℕ → ℝ} {p : ℕ → ℕ → ℝ} (sym : ∀ i j, p i j = p j i) {τ : ℕ → ℕ} (M : List T3)
    (h : ∀ f ∈ M, p (τ f.2.1) (τ f.2.2) = p f.2.1 f.2.2 ∧ p (τ f.2.2) (τ f.1) = p f.2.2 f.1 ∧ p (τ f.1) (τ f.2.1) = p f.1 f.2.1) :
    Rw w p ((M.map (mateT τ)).flatMap rot3) = (M.map fun f => gT (w (τ f.1)) (w (τ f.2.1)) (w (τ f.2.2)) (p f.2.1 f.2.2) (p f.2.2 f.1) (p f.1 f.2.1)).sum := by
  rw [angles_faces w sym, List.map_map]
  congr 1
  refine List.map_congr_left fun f hf => ?_
  obtain ⟨e1, e2, e3⟩ := h f hf
  simp only [Function.comp, mateT]
  rw [sym (τ f.2.2), e1, sym (τ f.2.1), e3, sym (τ f.1), e2]
  unfold gT
  rw [angle_comm (p f.2.1 f.2.2), angle_comm (p f.2.2 f.1), angle_comm (p f.1 f.2.1)]; ring

theorem ag_nonneg (Z : ℕ → V) (g : T3) : 0 ≤ ag Z g := arccos_nonneg _

/-- the angles around the vertex `c.1` are among the angles of the triangles at the line `c.1 % n` -/
theorem vertex_le {n : ℕ} {E : ℕ → ℕ × ℕ} {fs : List Trl} (ok : ∀ T ∈ fs, trOk n E T = true) {ch : List (ℕ × ℕ × List ℕ)}
    (chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm ((fs.map Trl.t ++ (fs.map Trl.t).map (mateT (LocK.mate n))).flatMap rot3))
    {Z : ℕ → V} (neg : ∀ i < n + n, Z (LocK.mate n i) = -Z i) {c : ℕ × ℕ × List ℕ} (hc : c ∈ ch) (cl : c.1 < n + n) :
    ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum
      ≤ (fs.map fun T => gT (if T.f.a = c.1 % n then 1 else 0) (if T.f.b = c.1 % n then 1 else 0) (if T.f.c = c.1 % n then 1 else 0) (Tammes.Loc.K.ip Z (E T.f.e1).1 (E T.f.e1).2) (Tammes.Loc.K.ip Z (E T.f.e2).1 (E T.f.e2).2)
          (Tammes.Loc.K.ip Z (E T.f.e3).1 (E T.f.e3).2)).sum := by
  let δ : ℕ → ℝ := fun i => if i = c.1 then 1 else 0
  have key : ∀ L : List (ℕ × ℕ × List ℕ), c ∈ L → ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum
      ≤ Rw δ (Tammes.Loc.K.ip Z) (L.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)) := by
    intro L hL
    have nn : ∀ L : List (ℕ × ℕ × List ℕ), 0 ≤ Rw δ (Tammes.Loc.K.ip Z) (L.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)) := fun L => by
      refine List.sum_nonneg fun a ha => ?_
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      exact mul_nonneg (by simp only [δ]; split_ifs <;> norm_num) (ag_nonneg Z g)
    induction L with
    | nil => cases hL
    | cons a L ih =>
      have sp : Rw δ (Tammes.Loc.K.ip Z) ((a :: L).flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3))
          = δ a.1 * ((arcs a.2.1 a.2.1 a.2.2).map fun p => ag Z (a.1, p)).sum + Rw δ (Tammes.Loc.K.ip Z) (L.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)) := by
        unfold Rw
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]; rfl
      rw [sp]
      rcases List.mem_cons.mp hL with rfl | hL
      · have : δ c.1 = 1 := if_pos rfl
        rw [this, one_mul]; linarith [nn L]
      · have : 0 ≤ δ a.1 * ((arcs a.2.1 a.2.1 a.2.2).map fun p => ag Z (a.1, p)).sum :=
          mul_nonneg (by simp only [δ]; split_ifs <;> norm_num) (List.sum_nonneg fun b hb => by obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb; exact ag_nonneg Z _)
        linarith [ih hL]
  refine (key ch hc).trans (le_of_eq ?_)
  have e : Rw δ (Tammes.Loc.K.ip Z) (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)) = Rw δ (Tammes.Loc.K.ip Z) ((fs.map Trl.t ++ (fs.map Trl.t).map (mateT (LocK.mate n))).flatMap rot3) :=
    (chains.map _).sum_eq
  have ap : Rw δ (Tammes.Loc.K.ip Z) ((fs.map Trl.t ++ (fs.map Trl.t).map (mateT (LocK.mate n))).flatMap rot3)
      = Rw δ (Tammes.Loc.K.ip Z) ((fs.map Trl.t).flatMap rot3) + Rw δ (Tammes.Loc.K.ip Z) (((fs.map Trl.t).map (mateT (LocK.mate n))).flatMap rot3) := by
    unfold Rw; rw [List.flatMap_append, List.map_append, List.sum_append]
  have lab : ∀ T ∈ fs, T.t.1 < n + n ∧ T.t.2.1 < n + n ∧ T.t.2.2 < n + n := fun T hT => by
    have := ok T hT
    simp only [trOk, Bool.and_eq_true, Nat.blt_eq] at this
    exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2⟩
  have pr : ∀ i < n + n, ∀ j < n + n, Tammes.Loc.K.ip Z (LocK.mate n i) (LocK.mate n j) = Tammes.Loc.K.ip Z i j := fun i hi j hj => by unfold Tammes.Loc.K.ip; rw [neg i hi, neg j hj, inner_neg_neg]
  rw [e, ap, angles_faces δ (Tammes.Loc.K.ip_comm Z), Rw_mates (Tammes.Loc.K.ip_comm Z) _ fun f hf => by
    obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hf
    obtain ⟨l1, l2, l3⟩ := lab T hT
    exact ⟨pr _ l2 _ l3, pr _ l3 _ l1, pr _ l1 _ l2⟩, ← List.sum_map_add, List.map_map]
  congr 1
  refine List.map_congr_left fun T hT => ?_
  obtain ⟨l1, l2, l3⟩ := lab T hT
  have := ok T hT
  simp only [trOk, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, d⟩, e1⟩, e2⟩, e3⟩ := this
  have dd : ∀ i < n + n, δ i + δ (LocK.mate n i) = if i % n = c.1 % n then 1 else 0 := fun i hi => by
    have n0 : 0 < n := by omega
    simp only [δ]
    rw [LocK.mate_eq]
    have mi : i % n = if i < n then i else i - n := by
      split_ifs with q
      · exact Nat.mod_eq_of_lt q
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have mc : c.1 % n = if c.1 < n then c.1 else c.1 - n := by
      split_ifs with q
      · exact Nat.mod_eq_of_lt q
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [mi, mc]
    split_ifs <;> first | omega | norm_num
  simp only [Function.comp]
  rw [← gT_add, dd _ l1, dd _ l2, dd _ l3, a, b, d, same_ip neg e1 l2 l3, same_ip neg e2 l3 l1, same_ip neg e3 l1 l2]

/-- a list of angles with their classes: the sum at the line `v` -/
theorem sumAt_lt (v : ℕ) : ∀ L : List (ℕ × ℕ × ℝ), (∀ a ∈ L, a.2.2 < (a.2.1 : ℝ) * (π / 6)) →
    (L.map fun a => (if a.1 = v then 1 else 0) * a.2.2).sum < (sumAt v (L.map fun a => (a.1, a.2.1)) : ℝ) * (π / 6)
      ∨ ((L.map fun a => (if a.1 = v then 1 else 0) * a.2.2).sum = 0 ∧ sumAt v (L.map fun a => (a.1, a.2.1)) = 0)
  | [], _ => .inr ⟨rfl, rfl⟩
  | a :: L, h => by
    have ih := sumAt_lt v L fun b hb => h b (List.mem_cons_of_mem _ hb)
    have h0 := h a List.mem_cons_self
    have e : sumAt v ((a :: L).map fun a => (a.1, a.2.1)) = (if a.1 = v then a.2.1 else 0) + sumAt v (L.map fun a => (a.1, a.2.1)) := by
      simp only [List.map_cons, sumAt, ite_rec, Nat.beq_eq]; rfl
    rw [e, List.map_cons, List.sum_cons]
    by_cases q : a.1 = v
    · simp only [if_pos q, one_mul]
      left
      push_cast
      rcases ih with ih | ⟨i1, i2⟩
      · linarith
      · rw [i1, i2]; push_cast; linarith
    · simp only [if_neg q, zero_mul, zero_add]
      exact ih

/-- the angles of a triangle with their classes -/
def angT (st : List Iv) (x : ℕ → ℝ) (t : Tr) : List (ℕ × ℕ × ℝ) :=
  let a := st.getD t.x ⟨0, 0⟩; let b := st.getD t.y ⟨0, 0⟩; let c := st.getD t.z ⟨0, 0⟩
  [(t.a, cls a b c, angle (x t.x) (x t.y) (x t.z)), (t.b, cls b c a, angle (x t.y) (x t.z) (x t.x)), (t.c, cls c a b, angle (x t.z) (x t.x) (x t.y))]

/-- **the test `fourOk`** bounds the sums of `vertex_le` -/
theorem four_sum {G : Geo} {st : List Iv} (four : fourOk G st = true) {x : ℕ → ℝ} (b : InB st x) (idx : ∀ t ∈ G.T, t.x < st.length ∧ t.y < st.length ∧ t.z < st.length)
    (det : ∀ t ∈ G.T, 0 < D (x t.x) (x t.y) (x t.z)) {v : ℕ} (hv : v < G.n) :
    (G.T.map fun t => gT (if t.a = v then 1 else 0) (if t.b = v then 1 else 0) (if t.c = v then 1 else 0) (x t.x) (x t.y) (x t.z)).sum < 4 * π := by
  simp only [fourOk, nd_iff, List.all_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.mem_range] at four
  obtain ⟨rng, sum⟩ := four
  have r (i : ℕ) (hi : i < st.length) : 0 < (st.getD i ⟨0, 0⟩).lo ∧ (st.getD i ⟨0, 0⟩).hi < 1073741824 := by
    rw [List.getD_eq_getElem _ _ hi]; exact rng _ (List.getElem_mem hi)
  have one (i : ℕ) (hi : i < st.length) : 0 < 1 - x i ^ 2 := by
    have h1 := b i hi
    have h2 : (0:ℝ) < (st.getD i ⟨0, 0⟩).lo := by exact_mod_cast (r i hi).1
    have h3 : ((st.getD i ⟨0, 0⟩).hi : ℝ) < 1073741824 := by exact_mod_cast (r i hi).2
    nlinarith
  have small : ∀ a ∈ G.T.flatMap (angT st x), a.2.2 < (a.2.1 : ℝ) * (π / 6) := fun a ha => by
    obtain ⟨t, ht, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨i1, i2, i3⟩ := idx t ht
    have g : Good (x t.x) (x t.y) (x t.z) := ⟨det t ht, one _ i1, one _ i2, one _ i3⟩
    simp only [angT, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact cls_lt g (b _ i1).1 (b _ i2) (b _ i3) (r _ i2).2 (r _ i3).2
    · exact cls_lt g.rot (b _ i2).1 (b _ i3) (b _ i1) (r _ i3).2 (r _ i1).2
    · exact cls_lt g.rot.rot (b _ i3).1 (b _ i1) (b _ i2) (r _ i1).2 (r _ i2).2
  have e1 : (G.T.map fun t => gT (if t.a = v then 1 else 0) (if t.b = v then 1 else 0) (if t.c = v then 1 else 0) (x t.x) (x t.y) (x t.z)).sum
      = ((G.T.flatMap (angT st x)).map fun a => (if a.1 = v then 1 else 0) * a.2.2).sum := by
    generalize G.T = T
    induction T with
    | nil => rfl
    | cons t T ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih, List.map_cons, List.sum_cons]
      congr 1
      simp only [angT, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, gT]
      rw [angle_comm (x t.x) (x t.y) (x t.z), angle_comm (x t.y) (x t.z) (x t.x), angle_comm (x t.z) (x t.x) (x t.y)]; ring
  have e2 : (G.T.flatMap (angT st x)).map (fun a => (a.1, a.2.1)) = G.T.flatMap (clsT st) := by
    rw [List.map_flatMap]; rfl
  rw [e1]
  have s : (sumAt v (G.T.flatMap (clsT st)) : ℝ) ≤ 24 := by exact_mod_cast sum v hv
  have := sumAt_lt v _ small
  rw [e2] at this
  rcases this with h | ⟨h, _⟩
  · nlinarith [pi_pos]
  · rw [h]; linarith [pi_pos]

end Lines.TriS
#print axioms Lines.TriS.vertex_le
#print axioms Lines.TriS.four_sum

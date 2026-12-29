import Lines.TriRow
import Lines.LocK

/-! # The angle sums `2 π` for the triangle rows

One configuration `Z` of `2 n` labels with `Z (mate i) = - Z i`; `M0`: one triangle of each antipodal pair; `ch`: the neighbours of each vertex in cyclic order.
* `angle_sum_four`: the angles around a vertex have the sum `2 π` as soon as all triangles have the same orientation and the sum is below `4 π`.
* `half_angles`: the weighted sum over the triangles of one half; `small` can be shown by the classes of corners (`Tammes/LocSum.lean`) or by any upper bounds of the angles on the box. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set Real
open scoped RealInnerProductSpace

theorem angle_sum_four {ι : Type*} {Y : ι → V} (hY : ∀ i, ‖Y i‖ = 1) {e : ℝ} (he : e = 1 ∨ e = -1) (v u : ι) (l : List ι)
    (h : ∀ p ∈ arcs u u l, 0 < e * det3 (Y v) (Y p.1) (Y p.2))
    (small : ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum < 4 * π) :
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
  have t := tele l u h
  rw [sub_self] at t
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.mp t
  have pos : 0 < ((arcs u u l).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y v, Y p.1⟫ ⟪Y v, Y p.2⟫).sum := by
    refine List.sum_pos _ (fun x hx => ?_) (by cases l <;> simp [arcs])
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact (angle_coe (hY p.1) (hY p.2) hz (h p hp)).2.2.1
  rw [← hn] at pos small ⊢
  rw [zsmul_eq_mul] at pos small ⊢
  have p1 : (0:ℝ) < n := by nlinarith [pi_pos]
  have p2 : (n:ℝ) < 2 := by nlinarith [pi_pos]
  have : n = 1 := by
    have a : 0 < n := by exact_mod_cast p1
    have b : n < 2 := by exact_mod_cast p2
    omega
  rw [this]; simp

/-- the angle at the corner `g` -/
def ag (Z : ℕ → V) (g : T3) : ℝ := angle (ip Z g.2.1 g.2.2) (ip Z g.1 g.2.1) (ip Z g.1 g.2.2)

/-- all angle sums, with weights, for any list `M` of triangles with the same orientation -/
theorem Rw_sum {Z : ℕ → V} (nZ : ∀ i, ‖Z i‖ = 1) {M : List T3} {ch : List (ℕ × ℕ × List ℕ)}
    (chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm (M.flatMap rot3))
    (ori : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M, 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2))
    (small : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum < 4 * π) (w : ℕ → ℝ) :
    Rw w (ip Z) (M.flatMap rot3) = (ch.map fun c => w c.1).sum * (2 * π) := by
  obtain ⟨e, he, oZ⟩ := ori
  have o := mem_rot3 (P := fun f => 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) oZ fun f h => by convert h using 2; unfold det3; ring
  have key : ∀ L : List (ℕ × ℕ × List ℕ), (∀ c ∈ L, c ∈ ch) →
      ((L.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).map fun g => w g.1 * angle (ip Z g.2.1 g.2.2) (ip Z g.1 g.2.1) (ip Z g.1 g.2.2)).sum
        = (L.map fun c => w c.1).sum * (2 * π) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a L ih =>
      intro hL
      have ha := hL a List.mem_cons_self
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih fun c hc => hL c (List.mem_cons_of_mem _ hc), List.map_cons, List.sum_cons, List.map_map, add_mul]
      congr 1
      have s := angle_sum_four nZ he a.1 a.2.1 a.2.2 (fun q hq => o _ (chains.subset (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨q, hq, rfl⟩⟩))) (small a ha)
      rw [← s, ← List.sum_map_mul_left]
      rfl
  unfold Rw
  rw [← (chains.map _).sum_eq]
  exact key ch fun _ h => h

theorem mate_lt {n v : ℕ} (h : v < n + n) : LocK.mate n v < n + n := by
  unfold LocK.mate
  split
  · next q => rw [Nat.blt_eq] at q; omega
  · next q => rw [← Bool.not_eq_true, Nat.blt_eq] at q; omega

/-- the orientation of a triangle and of its antipodal image agree -/
theorem ori_mate {n : ℕ} {Z : ℕ → V} (neg : ∀ i < n + n, Z (LocK.mate n i) = -Z i) {f : T3} (l1 : f.1 < n + n) (l2 : f.2.1 < n + n) (l3 : f.2.2 < n + n) :
    det3 (Z (mateT (LocK.mate n) f).1) (Z (mateT (LocK.mate n) f).2.1) (Z (mateT (LocK.mate n) f).2.2) = det3 (Z f.1) (Z f.2.1) (Z f.2.2) := by
  unfold mateT
  simp only [neg _ l1, neg _ l2, neg _ l3]
  unfold det3
  simp only [PiLp.neg_apply]
  ring

/-- **The weighted angle sum over one half of the triangles.** `w` is given on the lines (`w (mate v) = w v`). -/
theorem half_angles {n : ℕ} {Z : ℕ → V} (nZ : ∀ i, ‖Z i‖ = 1) (neg : ∀ i < n + n, Z (LocK.mate n i) = -Z i) {M0 : List T3} {ch : List (ℕ × ℕ × List ℕ)}
    (lab : ∀ f ∈ M0, f.1 < n + n ∧ f.2.1 < n + n ∧ f.2.2 < n + n)
    (chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm ((M0 ++ M0.map (mateT (LocK.mate n))).flatMap rot3))
    (ori : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ f ∈ M0, 0 < e * det3 (Z f.1) (Z f.2.1) (Z f.2.2))
    (small : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum < 4 * π) {w : ℕ → ℝ} (hw : ∀ v < n + n, w (LocK.mate n v) = w v) :
    (M0.map fun f => gT (w f.1) (w f.2.1) (w f.2.2) (ip Z f.2.1 f.2.2) (ip Z f.2.2 f.1) (ip Z f.1 f.2.1)).sum = (ch.map fun c => w c.1).sum * π := by
  obtain ⟨e, he, oZ⟩ := ori
  have a := Rw_sum nZ chains ⟨e, he, fun f hf => by
    rcases List.mem_append.mp hf with hf | hf
    · exact oZ f hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      obtain ⟨l1, l2, l3⟩ := lab g hg
      rw [ori_mate neg l1 l2 l3]; exact oZ g hg⟩ small w
  have pr : ∀ i < n + n, ∀ j < n + n, ip Z (LocK.mate n i) (LocK.mate n j) = ip Z i j := fun i hi j hj => by unfold ip; rw [neg i hi, neg j hj, inner_neg_neg]
  rw [Rw_mate (ip_comm Z) M0 fun f hf => by
    obtain ⟨l1, l2, l3⟩ := lab f hf
    exact ⟨hw _ l1, hw _ l2, hw _ l3, pr _ l2 _ l3, pr _ l3 _ l1, pr _ l1 _ l2⟩, angles_faces w (ip_comm Z)] at a
  linarith

/-- the sums around the vertices are below `4 π` when the corners have upper bounds `K` with sums at most `4 π` -/
theorem small_of {Z : ℕ → V} {ch : List (ℕ × ℕ × List ℕ)} {K : T3 → ℝ} (lt : ∀ c ∈ ch, ∀ p ∈ arcs c.2.1 c.2.1 c.2.2, ag Z (c.1, p) < K (c.1, p))
    (sum : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => K (c.1, p)).sum ≤ 4 * π) : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum < 4 * π := fun c hc => by
  refine lt_of_lt_of_le ?_ (sum c hc)
  have ne : arcs c.2.1 c.2.1 c.2.2 ≠ [] := by cases c.2.2 <;> simp [arcs]
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ ne
  exact List.sum_lt_sum _ _ (fun p hp => (lt c hc p hp).le) ⟨p, hp, lt c hc p hp⟩

end Lines.TriS
#print axioms Lines.TriS.half_angles
#print axioms Lines.TriS.small_of

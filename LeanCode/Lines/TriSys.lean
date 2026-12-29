import Lines.TriSum
import Lines.TriEnds
import Lines.TriFace

/-! # The triangle rows for the configurations of a map

`Trl`: a triangle with its labels below `2 n`, the lines and edges of `Fc`, and a sign for each side (the two triangles of an edge have opposite signs).
`Sys n fs x`: the products `x` have all angle sums. `sys_of`: it holds for the products of `n` lines with this triangulation (orientation, angles around each vertex below `4 π`).
`Sys.dead`, `Sys.ends`: the rows, with the angle sum and the linear parts `sign * l e` already done. A program only shows `FaceOk` and `EndOk`. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Set Real
open scoped RealInnerProductSpace

structure Trl where
  t : T3
  f : Fc
  s1 : ℤ
  s2 : ℤ
  s3 : ℤ

/-- the pairs of labels `p`, `q` have the same product: equal, exchanged, or antipodal -/
def same (n : ℕ) (p q : ℕ × ℕ) : Bool :=
  (p.1 == q.1 && p.2 == q.2) || (p.1 == q.2 && p.2 == q.1) || (p.1 == LocK.mate n q.1 && p.2 == LocK.mate n q.2) || (p.1 == LocK.mate n q.2 && p.2 == LocK.mate n q.1)

/-- the numbers of a triangle fit; `E e`: the two labels of the edge `e` -/
def trOk (n : ℕ) (E : ℕ → ℕ × ℕ) (T : Trl) : Bool :=
  Nat.blt T.t.1 (n + n) && Nat.blt T.t.2.1 (n + n) && Nat.blt T.t.2.2 (n + n) && T.f.a == T.t.1 % n && T.f.b == T.t.2.1 % n && T.f.c == T.t.2.2 % n
    && same n (E T.f.e1) (T.t.2.1, T.t.2.2) && same n (E T.f.e2) (T.t.2.2, T.t.1) && same n (E T.f.e3) (T.t.1, T.t.2.1)

/-- all sides of all triangles with their signs -/
def sides (fs : List Trl) : List (ℕ × ℤ) := fs.flatMap fun T => [(T.f.e1, T.s1), (T.f.e2, T.s2), (T.f.e3, T.s3)]

/-- the products `x` satisfy all angle sums -/
def Sys (n : ℕ) (fs : List Trl) (x : ℕ → ℝ) : Prop :=
  ∀ w : ℕ → ℝ, (fs.map fun T => gT (w T.f.a) (w T.f.b) (w T.f.c) (x T.f.e1) (x T.f.e2) (x T.f.e3)).sum = 2 * π * ((List.range n).map w).sum

theorem same_ip {n : ℕ} {Z : ℕ → V} (neg : ∀ i < n + n, Z (LocK.mate n i) = -Z i) {p q : ℕ × ℕ} (h : same n p q = true) (h1 : q.1 < n + n) (h2 : q.2 < n + n) :
    ip Z p.1 p.2 = ip Z q.1 q.2 := by
  simp only [same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((⟨a, b⟩ | ⟨a, b⟩) | ⟨a, b⟩) | ⟨a, b⟩ <;> rw [a, b]
  · exact ip_comm Z _ _
  · unfold ip; rw [neg _ h1, neg _ h2, inner_neg_neg]
  · unfold ip; rw [neg _ h1, neg _ h2, inner_neg_neg]; exact ip_comm Z _ _

theorem mate_mod {n v : ℕ} (h : v < n + n) : LocK.mate n v % n = v % n := by
  unfold LocK.mate
  split
  · next q => rw [Nat.add_mod_right]
  · next q =>
    rw [← Bool.not_eq_true, Nat.blt_eq] at q
    exact (Nat.mod_eq_sub_mod (by omega)).symm

/-- the sum of the weights over all labels is twice the sum over the lines -/
theorem two_lines (n : ℕ) (w : ℕ → ℝ) : ((List.range (n + n)).map fun v => w (v % n)).sum = 2 * ((List.range n).map w).sum := by
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, two_mul]
  congr 2
  · exact List.map_congr_left fun v hv => by rw [Nat.mod_eq_of_lt (List.mem_range.mp hv)]
  · refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (List.mem_range.mp hv)]

/-- **The products of `n` lines with the triangulation `fs` satisfy the angle sums.** -/
theorem sys_of {n : ℕ} {E : ℕ → ℕ × ℕ} {fs : List Trl} (ok : ∀ T ∈ fs, trOk n E T = true) {ch : List (ℕ × ℕ × List ℕ)} (all : (ch.map fun c => c.1).Perm (List.range (n + n)))
    (chains : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm ((fs.map Trl.t ++ (fs.map Trl.t).map (mateT (LocK.mate n))).flatMap rot3))
    {Z : ℕ → V} (nZ : ∀ i, ‖Z i‖ = 1) (neg : ∀ i < n + n, Z (LocK.mate n i) = -Z i)
    (ori : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∀ T ∈ fs, 0 < e * det3 (Z T.t.1) (Z T.t.2.1) (Z T.t.2.2))
    (small : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag Z (c.1, p)).sum < 4 * π) : Sys n fs fun e => ip Z (E e).1 (E e).2 := fun w => by
  have lab : ∀ T ∈ fs, T.t.1 < n + n ∧ T.t.2.1 < n + n ∧ T.t.2.2 < n + n := fun T hT => by
    have := ok T hT
    simp only [trOk, Bool.and_eq_true, Nat.blt_eq] at this
    exact ⟨this.1.1.1.1.1.1.1.1, this.1.1.1.1.1.1.1.2, this.1.1.1.1.1.1.2⟩
  have h := half_angles nZ neg (M0 := fs.map Trl.t) (fun f hf => by obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hf; exact lab T hT) chains
    (by obtain ⟨e, he, o⟩ := ori; exact ⟨e, he, fun f hf => by obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hf; exact o T hT⟩) small (w := fun v => w (v % n))
    fun v hv => by rw [mate_mod hv]
  rw [show (ch.map fun c => w (c.1 % n)) = (ch.map fun c => c.1).map fun v => w (v % n) by rw [List.map_map]; rfl, (all.map _).sum_eq, two_lines, List.map_map] at h
  rw [show 2 * π * ((List.range n).map w).sum = 2 * ((List.range n).map w).sum * π by ring, ← h]
  congr 1
  refine List.map_congr_left fun T hT => ?_
  obtain ⟨l1, l2, l3⟩ := lab T hT
  have := ok T hT
  simp only [trOk, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨_, a⟩, b⟩, c⟩, e1⟩, e2⟩, e3⟩ := this
  simp only [Function.comp]
  rw [a, b, c, same_ip neg e1 l2 l3, same_ip neg e2 l3 l1, same_ip neg e3 l1 l2]

/-- opposite signs cancel -/
theorem sides_zero {m : ℕ} {O : List (ℕ × ℤ)} (perm : O.Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) (L : ℕ → ℝ) : (O.map fun o => (o.2 : ℝ) * L o.1).sum = 0 := by
  rw [(perm.map _).sum_eq]
  generalize List.range m = r
  induction r with
  | nil => rfl
  | cons e r ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp

/-- the linear parts `sign * l e` -/
def Lin (l : ℕ → ℝ) (T : Trl) (t : Cf) : Prop := t.k1 = T.s1 * l T.f.e1 ∧ t.k2 = T.s2 * l T.f.e2 ∧ t.k3 = T.s3 * l T.f.e3

theorem lin_zero {m : ℕ} {fs : List Trl} (perm : (sides fs).Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) {l x : ℕ → ℝ} {C : Trl → Cf} (hC : ∀ T ∈ fs, Lin l T (C T)) :
    (fs.map fun T => (C T).k1 * x T.f.e1 + (C T).k2 * x T.f.e2 + (C T).k3 * x T.f.e3).sum = 0 := by
  rw [← sides_zero perm fun e => l e * x e]
  clear perm
  unfold sides
  induction fs with
  | nil => rfl
  | cons T fs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ← ih fun T h => hC T (List.mem_cons_of_mem _ h), List.map_cons, List.sum_cons]
    obtain ⟨a, b, c⟩ := hC T List.mem_cons_self
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a, b, c]; ring

/-- all products lie in the box -/
def InBox (m : ℕ) (lo hi x : ℕ → ℝ) : Prop := ∀ e < m, x e ∈ Icc (lo e) (hi e)

section rows
variable {n m : ℕ} {fs : List Trl} {x lo hi h : ℕ → ℝ}

theorem side_lt (perm : (sides fs).Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) {T : Trl} (hT : T ∈ fs) : T.f.e1 < m ∧ T.f.e2 < m ∧ T.f.e3 < m := by
  have k : ∀ o ∈ sides fs, o.1 < m := fun o ho => by
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp (perm.subset ho)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact List.mem_range.mp he
  have s (o : ℕ × ℤ) (ho : o ∈ [(T.f.e1, T.s1), (T.f.e2, T.s2), (T.f.e3, T.s3)]) : o.1 < m := k o (List.mem_flatMap.mpr ⟨T, hT, ho⟩)
  exact ⟨s (T.f.e1, T.s1) (by simp), s (T.f.e2, T.s2) (by simp), s (T.f.e3, T.s3) (by simp)⟩

theorem InBox.side (b : InBox m lo hi x) (perm : (sides fs).Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) {T : Trl} (hT : T ∈ fs) :
    x T.f.e1 ∈ Icc (lo T.f.e1) (hi T.f.e1) ∧ x T.f.e2 ∈ Icc (lo T.f.e2) (hi T.f.e2) ∧ x T.f.e3 ∈ Icc (lo T.f.e3) (hi T.f.e3) :=
  have s := side_lt perm hT
  ⟨b _ s.1, b _ s.2.1, b _ s.2.2⟩

/-- **A row that closes the box** (`w`: weights of the lines, `l`: numbers of the edges) -/
theorem Sys.dead (sys : Sys n fs x) (box : InBox m lo hi x) (perm : (sides fs).Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) {w l : ℕ → ℝ} {C : Trl → Cf}
    (hC : ∀ T ∈ fs, Lin l T (C T)) (ok : ∀ T ∈ fs, FaceOk w lo hi h T.f (C T)) (big : 2 * π * ((List.range n).map w).sum < (fs.map fun T => (C T).m - corrB h T.f (C T)).sum) : False := by
  refine row_dead (R := fs.map fun T => (T.f, C T)) (w := w) (lo := lo) (hi := hi) (h := h) (x := x) (K := 0) ?_ ?_ ((List.map_map ▸ rfl : _ = _).trans (sys w)) ?_ ?_
  · intro s hs; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hs; exact ok T hT
  · intro s hs; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hs; exact box.side perm hT
  · rw [List.map_map]; exact (lin_zero perm hC).le
  · rw [List.map_map, add_zero]; exact big

/-- **A row with both ends of the product of `e`**, `S`: the triangle with the own bounds `m0`, `m1`; then `ends_dead`, `ends_lo`, `ends_hi` -/
theorem Sys.ends (sys : Sys n fs x) (box : InBox m lo hi x) (perm : (sides fs).Perm ((List.range m).flatMap fun e => [(e, 1), (e, -1)])) {w l : ℕ → ℝ} {C : Trl → Cf}
    (hC : ∀ T ∈ fs, Lin l T (C T)) (ok : ∀ T ∈ fs, FaceOk w lo hi h T.f (C T)) {S : Trl} {fs' : List Trl} (first : fs.Perm (S :: fs')) {e : ℕ} (he : e < m) {m0 m1 u v : ℝ}
    (special : EndOk w lo hi h S.f (C S) e m0 m1)
    (hu : u ≤ m0 + ((fs'.map fun T => (C T).m - corrB h T.f (C T)).sum - corrB h S.f (C S) - 2 * π * ((List.range n).map w).sum))
    (hv : v ≤ m1 + ((fs'.map fun T => (C T).m - corrB h T.f (C T)).sum - corrB h S.f (C S) - 2 * π * ((List.range n).map w).sum)) :
    (hi e - x e) * u + (x e - lo e) * v ≤ 0 := by
  refine row_ends (R := fs.map fun T => (T.f, C T)) (R' := fs'.map fun T => (T.f, C T)) (s := (S.f, C S)) (first.map _) ?_ special (box e he) ?_ (A := 2 * π * ((List.range n).map w).sum)
    ?_ ?_ (by rw [List.map_map]; exact hu) (by rw [List.map_map]; exact hv)
  · intro s hs; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hs; exact ok T (first.symm.subset (List.mem_cons_of_mem _ hT))
  · intro s hs; obtain ⟨T, hT, rfl⟩ := List.mem_map.mp hs; exact box.side perm hT
  · rw [List.map_map]; exact sys w
  · rw [List.map_map]; exact lin_zero perm hC
end rows

end Lines.TriS
#print axioms Lines.TriS.sys_of
#print axioms Lines.TriS.Sys.dead
#print axioms Lines.TriS.Sys.ends

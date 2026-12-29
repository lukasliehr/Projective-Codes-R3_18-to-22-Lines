import Lines.GeoPair
import Tammes.DegHub
import Tammes.DegThree

/-! # Sums over the tiles with labels at the vertices

`Lab`: weights and corner prices for labels, convexity for pairs of labels, and a constant transfer `B i j k` on the side `i j` of a tile with the third label `k`. `Lab.sum`: if the transfers of the
two tiles at every edge cancel and every tile satisfies its bound, the stars of all vertices together are at most `12 λ`.

`two_hub`: a vertex `z` of degree 3 comes with its antipode, and their stars are disjoint. Labels: 0 for `z`, `τ z`; `κ v` between 1 and `m` for the neighbours of `z`, `m + κ v` for those of `τ z`;
`2 m + 1 + κ v` for the others. The two tiles at an edge between two neighbours of `z` are treated differently (`rim`): one of them has the corner `z`. -/

noncomputable section
namespace Lines
open Finset Tammes Tammes.Hull27 Tammes.CertK
open Tammes.Hull27.Atlas (mem_nbr)
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

structure Lab where
  w : ℕ → ℤ
  p : ℕ → ℤ
  n : ℕ → ℕ → ℕ
  q : ℕ → ℕ → ℕ
  B : ℕ → ℕ → ℕ → ℤ

namespace Lab
variable (D : Lab)
def sd (i j : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.w i + D.w j, D.n (min i j) (max i j), D.q (min i j) (max i j), 0)
def tr (i j k : ℕ) : ℤ := D.B (min i j) (max i j) k
def tot (i j k : ℕ) : ℤ := D.p i + D.p j + D.p k - (D.tr i j k + D.tr j k i + D.tr k i j)
def row (i j k : ℕ) : Row := (D.sd i j, D.sd j k, D.sd k i, D.tot i j k)
/-- the star of a vertex with the label `i` and the degree `d`, times `10 ^ 6` -/
def st (lam : ℤ) (i d : ℕ) : ℤ := D.w i * piHi + (-(d * D.p i) + lam * (6 - d)) * 10 ^ 6

theorem sd_comm (i j : ℕ) : D.sd i j = D.sd j i := by unfold sd; rw [min_comm, max_comm, add_comm]
theorem tr_comm (i j k : ℕ) : D.tr i j k = D.tr j i k := by unfold tr; rw [min_comm, max_comm]
variable {D}
theorem rot {i j k : ℕ} (h : Holds c0 (D.row i j k)) : Holds c0 (D.row j k i) := by
  have := TileBound.rot' h
  have e : D.tot j k i = D.tot i j k := by unfold tot; ring
  unfold Holds row; rw [e]; exact this
theorem swap {i j k : ℕ} (h : Holds c0 (D.row i j k)) : Holds c0 (D.row k j i) := by
  have := TileBound.rot' (TileBound.swap' h)
  have e : D.tot k j i = D.tot i j k := by unfold tot; rw [D.tr_comm k j, D.tr_comm j i, D.tr_comm i k]; ring
  unfold Holds row; rw [e, D.sd_comm k j, D.sd_comm j i, D.sd_comm i k]; exact this

/-- the rows for labels in `L`, `i ≤ j ≤ k`, if `ad i j k` -/
def rows (D : Lab) (L : List ℕ) (ad : ℕ → ℕ → ℕ → Bool) : List Row :=
  L.flatMap fun i => L.flatMap fun j => L.filterMap fun k => if (Nat.ble i j && (Nat.ble j k && ad i j k)) = true then some (D.row i j k) else none

theorem of_rows {L : List ℕ} {ad : ℕ → ℕ → ℕ → Bool} (ar : ∀ i j k, ad j k i = ad i j k) (as : ∀ i j k, ad k j i = ad i j k) (h : ∀ r ∈ D.rows L ad, Holds c0 r)
    {i j k : ℕ} (hi : i ∈ L) (hj : j ∈ L) (hk : k ∈ L) (a : ad i j k = true) : Holds c0 (D.row i j k) := by
  refine of_sorted3 (Q := fun i j k => i ∈ L → j ∈ L → k ∈ L → ad i j k = true → Holds c0 (D.row i j k)) (fun i j k h a b c d => Lab.rot (h c a b (by rw [← ar]; exact d)))
    (fun i j k h a b c d => Lab.swap (h c b a (by rw [← as]; exact d))) (fun i j k ij jk a b c d => h _ ?_) i j k hi hj hk a
  exact List.mem_flatMap.mpr ⟨i, a, List.mem_flatMap.mpr ⟨j, b, List.mem_filterMap.mpr ⟨k, c, by
    rw [if_pos]; simp only [Bool.and_eq_true, Nat.ble_eq]; exact ⟨ij, jk, d⟩⟩⟩⟩

/-- **The sum of the stars** -/
theorem sum (D : Lab) (h1 : c0 < 1) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (l : Fin N → ℕ) (w0 : ∀ v, D.w (l v) ≤ 0)
    (anti : ∀ x u, T.edge x u → D.tr (l x) (l u) (l (T.turn u x)) = -D.tr (l x) (l u) (l (T.turn x u))) (ok : ∀ x u y, T.Tri x u y → Holds c0 (D.row (l x) (l u) (l y)))
    (lam : ℤ) (m : Fin N → ℤ) (hm : ∀ v, m v ≤ D.st lam (l v) (T.nbr v).card) : ∑ v, m v ≤ 12 * lam * 10 ^ 6 := by
  have r := H.sphere.toRegular
  have key := sum_corners r H.toMetric s h1 (fun v => D.w (l v)) (fun x u => D.n (min (l x) (l u)) (max (l x) (l u))) (fun x u => D.q (min (l x) (l u)) (max (l x) (l u)))
    (fun _ _ => 0) (fun x _ => D.p (l x)) (fun x u => D.tr (l x) (l u) (l (T.turn x u))) (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _)
    (fun x u _ => by rw [min_comm, max_comm]) (fun x u _ => by rw [min_comm, max_comm]) (fun _ _ _ => by simp) (fun x u e => by rw [D.tr_comm]; exact anti x u e)
    fun x u y t => by
      rw [t.a.next, t.b.next, t.c.next]
      exact ok x u y t
  have e : ∀ x, ∑ u ∈ T.nbr x, D.p (l x) = (T.nbr x).card * D.p (l x) := fun x => by rw [sum_const, nsmul_eq_mul]
  simp only [e] at key
  have := H.fin_sum (Z := 0) (p := fun v => D.p (l v)) (m := m) w0 (by simpa using key) lam hm
  linarith

end Lab

/-! ## Two antipodal centres -/

/-- the data: labels 0 for the centre, `1 … m` for its neighbours, `m + 1, …` for the other vertices; `e`: `((i, j, rim), n, q, t)` for `i ≤ j`, where `rim` stands for an edge between two
neighbours of the same centre: the bound of the tile on the side of the centre is lowered by `t`, that of the other tile is raised by `t` -/
structure HubL where
  /-- no neighbour of one centre is adjacent to a neighbour of the other one -/
  far : Bool := false
  /-- different neighbours of a centre have different labels -/
  one : Bool := false
  m : ℕ
  w : List ℤ
  p : List ℤ
  e : List ((ℕ × ℕ × Bool) × ℕ × ℕ × ℤ)

namespace HubL
variable (D : HubL)
/-- the kind of a label: 0 centre, 1 and 2 neighbours of the two centres, 3 others -/
def cl (i : ℕ) : ℕ := if i = 0 then 0 else if i ≤ D.m then 1 else if i ≤ 2 * D.m then 2 else 3
def base (i : ℕ) : ℕ := if i ≤ D.m then i else i - D.m
def rm (a b : ℕ) : Bool := decide (a = b ∧ (a = 1 ∨ a = 2))
def look (i j : ℕ) : ℕ × ℕ × ℤ := (D.e.lookup (min (D.base i) (D.base j), max (D.base i) (D.base j), rm (D.cl i) (D.cl j))).getD (0, 0, 0)
def lab : Lab where
  w i := D.w.getD (D.base i) 0
  p i := D.p.getD (D.base i) 0
  n i j := (D.look i j).1
  q i j := (D.look i j).2.1
  B i j k := if rm (D.cl i) (D.cl j) then (if k = 0 then (D.look i j).2.2 else -(D.look i j).2.2) else 0
/-- the kinds of the corners of a tile -/
def okc (a b c : ℕ) : Bool := if a = 0 then rm b c else if b = 0 then rm c a else if c = 0 then rm a b else !(rm a b && rm b c)
/-- not a neighbour of the first centre and one of the second centre -/
def sep (a b c : ℕ) : Bool := !((a = 1 || b = 1 || c = 1) && (a = 2 || b = 2 || c = 2))
/-- not two equal labels of neighbours -/
def dif (i j k : ℕ) : Bool := !((i = j && (D.cl i = 1 || D.cl i = 2)) || ((j = k && (D.cl j = 1 || D.cl j = 2)) || (k = i && (D.cl k = 1 || D.cl k = 2))))
def ad (i j k : ℕ) : Bool := okc (D.cl i) (D.cl j) (D.cl k) && ((!D.far || sep (D.cl i) (D.cl j) (D.cl k)) && (!D.one || D.dif i j k))
/-- `k`: the number of labels of the other vertices -/
def rows (k : ℕ) : List Row := D.lab.rows (List.range (2 * D.m + 1 + k)) D.ad
def st (lam : ℤ) (i d : ℕ) : ℤ := D.w.getD i 0 * piHi + (-(d * D.p.getD i 0) + lam * (6 - d)) * 10 ^ 6

theorem cl_lt (i : ℕ) : D.cl i < 4 := by unfold cl; split_ifs <;> omega
theorem okc_rot : ∀ a < 4, ∀ b < 4, ∀ c < 4, okc b c a = okc a b c := by decide
theorem okc_swap : ∀ a < 4, ∀ b < 4, ∀ c < 4, okc c b a = okc a b c := by decide

theorem sep_rot (a b c : ℕ) : sep b c a = sep a b c := by unfold sep; congr 1; congr 1 <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto)
theorem sep_swap (a b c : ℕ) : sep c b a = sep a b c := by unfold sep; congr 1; congr 1 <;> (rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto)
theorem dif_rot (i j k : ℕ) : D.dif j k i = D.dif i j k := by
  unfold dif; congr 1; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; tauto
theorem dif_swap (i j k : ℕ) : D.dif k j i = D.dif i j k := by
  unfold dif; congr 1; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor <;> rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> tauto
theorem ad_rot (i j k : ℕ) : D.ad j k i = D.ad i j k := by unfold ad; rw [okc_rot _ (D.cl_lt i) _ (D.cl_lt j) _ (D.cl_lt k), sep_rot, dif_rot]
theorem ad_swap (i j k : ℕ) : D.ad k j i = D.ad i j k := by unfold ad; rw [okc_swap _ (D.cl_lt i) _ (D.cl_lt j) _ (D.cl_lt k), sep_swap, dif_swap]

open Classical in
/-- the label of a vertex -/
def lb (T : Atlas N) (τ : Equiv.Perm (Fin N)) (z : Fin N) (κ : Fin N → ℕ) (v : Fin N) : ℕ :=
  if v = z ∨ v = τ z then 0 else if T.edge z v then κ v else if T.edge (τ z) v then D.m + κ v else 2 * D.m + 1 + κ v

/-- **Two antipodal centres `z`, `τ z` of degree `d`**: `a v` bounds the star of a neighbour, `M` the star of a vertex that is not a neighbour. -/
theorem sum (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) {z : Fin N} {d : ℕ} (hd : (T.nbr z).card = d)
    (rim : ∀ x u, T.edge z x → T.edge z u → T.edge x u → T.turn x u = z ∨ T.turn u x = z) (three : ∀ x u y, T.Tri x u y → ¬ (T.edge z x ∧ T.edge z u ∧ T.edge z y))
    (sp : D.far = true → ∀ x u, T.edge z x → T.edge (τ z) u → ¬ T.edge x u) (κ : Fin N → ℕ)
    (dis1 : D.one = true → ∀ C, C = z ∨ C = τ z → ∀ x u, T.edge C x → T.edge C u → x ≠ u → κ x ≠ κ u) {k : ℕ} (hU : ∀ v, T.edge z v ∨ T.edge (τ z) v → 1 ≤ κ v ∧ κ v ≤ D.m) (hO : ∀ v, ¬ (v = z ∨ v = τ z) → ¬ (T.edge z v ∨ T.edge (τ z) v) → κ v < k)
    (rows : ∀ r ∈ D.rows k, Holds c0 r) (w0 : ∀ i < D.m + 1 + k, D.w.getD i 0 ≤ 0) (lam M : ℤ) (a : Fin N → ℤ) (ha : ∀ v, T.edge z v ∨ T.edge (τ z) v → a v ≤ D.st lam (κ v) (T.nbr v).card)
    (hM : ∀ v, ¬ (v = z ∨ v = τ z) → ¬ (T.edge z v ∨ T.edge (τ z) v) → M ≤ D.st lam (D.m + 1 + κ v) (T.nbr v).card) :
    2 * D.st lam 0 d + ∑ v ∈ T.nbr z, (a v + a (τ v)) + (N - 2 - 2 * d) * M ≤ 12 * lam * 10 ^ 6 := by
  classical
  have r := H.reg
  have dis := H.star_disjoint h0 h2 z
  have zt : z ≠ τ z := fun e => H.anti.ne z e.symm
  have a1 {v} (e : T.edge z v) : ¬ (v = z ∨ v = τ z) := fun q => q.elim (fun q => (r.ne e) q.symm) fun q => H.not_tau h0 h2 z (q ▸ e)
  have a2 {v} (e : T.edge (τ z) v) : ¬ (v = z ∨ v = τ z) := fun q => q.elim (fun q => H.not_tau h0 h2 z (r.rev (q ▸ e))) fun q => (r.ne e) q.symm
  have a3 {v} (e : T.edge z v) (f : T.edge (τ z) v) : False :=
    disjoint_left.mp dis (mem_insert_of_mem (mem_nbr.mpr e)) (mem_insert_of_mem (mem_nbr.mpr f))
  let l := D.lb T τ z κ
  have l0 {v} (h : v = z ∨ v = τ z) : l v = 0 := if_pos h
  have l1 {v} (h : T.edge z v) : l v = κ v := (if_neg (a1 h)).trans (if_pos h)
  have l2 {v} (h : T.edge (τ z) v) : l v = D.m + κ v := (if_neg (a2 h)).trans ((if_neg fun e => a3 e h).trans (if_pos h))
  have l3 {v} (h : ¬ (v = z ∨ v = τ z)) (e : ¬ (T.edge z v ∨ T.edge (τ z) v)) : l v = 2 * D.m + 1 + κ v :=
    (if_neg h).trans ((if_neg fun f => e (Or.inl f)).trans (if_neg fun f => e (Or.inr f)))
  -- the kinds
  have c0' {v} (h : v = z ∨ v = τ z) : D.cl (l v) = 0 := by rw [l0 h]; rfl
  have c1 {v} (h : T.edge z v) : D.cl (l v) = 1 := by
    have := hU v (Or.inl h); rw [l1 h]; unfold cl; rw [if_neg (by omega), if_pos this.2]
  have c2 {v} (h : T.edge (τ z) v) : D.cl (l v) = 2 := by
    have := hU v (Or.inr h); rw [l2 h]; unfold cl; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have c3 {v} (h : ¬ (v = z ∨ v = τ z)) (e : ¬ (T.edge z v ∨ T.edge (τ z) v)) : D.cl (l v) = 3 := by
    rw [l3 h e]; unfold cl; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have k1 {v} (h : D.cl (l v) = 1) : T.edge z v := by
    by_cases p : v = z ∨ v = τ z
    · rw [c0' p] at h; omega
    by_cases q : T.edge z v ∨ T.edge (τ z) v
    · exact q.elim id fun q => by rw [c2 q] at h; omega
    · rw [c3 p q] at h; omega
  have k2 {v} (h : D.cl (l v) = 2) : T.edge (τ z) v := by
    by_cases p : v = z ∨ v = τ z
    · rw [c0' p] at h; omega
    by_cases q : T.edge z v ∨ T.edge (τ z) v
    · exact q.elim (fun q => by rw [c1 q] at h; omega) id
    · rw [c3 p q] at h; omega
  have k0 {v} : l v = 0 ↔ v = z ∨ v = τ z := ⟨fun h => by
    by_contra p
    have : D.cl (l v) = 0 := by rw [h]; rfl
    by_cases q : T.edge z v ∨ T.edge (τ z) v
    · rcases q with q | q
      · rw [c1 q] at this; omega
      · rw [c2 q] at this; omega
    · rw [c3 p q] at this; omega, l0⟩
  -- the second centre
  have tn {x u} (e : T.edge x u) : T.turn (τ x) (τ u) = τ (T.turn u x) := H.map.turn_right H.anti.inv r e
  have ex {x} : T.edge (τ z) x ↔ T.edge z (τ x) := H.edge_swap.symm
  have rim' : ∀ x u, T.edge (τ z) x → T.edge (τ z) u → T.edge x u → T.turn x u = τ z ∨ T.turn u x = τ z := fun x u hx hu e => by
    have e' : T.edge (τ x) (τ u) := H.edge_iff.mpr e
    have ii := H.anti.inv
    rcases rim (τ x) (τ u) (ex.mp hx) (ex.mp hu) e' with q | q
    · right; rw [tn e] at q; rw [← q, ii]
    · left; rw [tn (r.rev e)] at q; rw [← q, ii]
  have three' : ∀ x u y, T.Tri x u y → ¬ (T.edge (τ z) x ∧ T.edge (τ z) u ∧ T.edge (τ z) y) := fun x u y t e =>
    three _ _ _ (H.tri t) ⟨ex.mp e.2.1, ex.mp e.1, ex.mp e.2.2⟩
  have rmk {x u} : rm (D.cl (l x)) (D.cl (l u)) = true ↔ (T.edge z x ∧ T.edge z u) ∨ (T.edge (τ z) x ∧ T.edge (τ z) u) := by
    unfold rm; rw [decide_eq_true_iff]
    constructor
    · rintro ⟨e, h | h⟩
      · exact Or.inl ⟨k1 h, k1 (e ▸ h)⟩
      · exact Or.inr ⟨k2 h, k2 (e ▸ h)⟩
    · rintro (⟨e, f⟩ | ⟨e, f⟩)
      · rw [c1 e, c1 f]; exact ⟨rfl, Or.inl rfl⟩
      · rw [c2 e, c2 f]; exact ⟨rfl, Or.inr rfl⟩
  have mem v : l v ∈ List.range (2 * D.m + 1 + k) := by
    rw [List.mem_range]
    by_cases p : v = z ∨ v = τ z
    · rw [l0 p]; omega
    by_cases q : T.edge z v ∨ T.edge (τ z) v
    · have := hU v q
      rcases q with q | q
      · rw [l1 q]; omega
      · rw [l2 q]; omega
    · have := hO v p q; rw [l3 p q]; omega
  -- transfers
  have mk : ∀ {C : Fin N}, (C = z ∨ C = τ z) → (∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C) → ∀ x u, T.edge x u → T.edge C x → T.edge C u →
      (l (T.turn x u) = 0 ∧ l (T.turn u x) ≠ 0) ∨ (l (T.turn x u) ≠ 0 ∧ l (T.turn u x) = 0) := fun {C} hC rm x u e hx hu => by
    have ne := r.sides e
    have no : ∀ v, T.edge x v → l v = 0 → v = C := fun v ev hv => by
      by_contra q
      rcases hC with rfl | rfl <;> rcases k0.mp hv with rfl | rfl
      · exact q rfl
      · exact a3 hx (r.rev ev)
      · exact a3 (r.rev ev) hx
      · exact q rfl
    have e1 : T.edge x (T.turn x u) := r.rev (r.corner e).yx
    have e2 : T.edge x (T.turn u x) := (r.corner (r.rev e)).uy
    have lC : l C = 0 := l0 hC
    rcases rm x u hx hu e with q | q
    · left; exact ⟨by rw [q]; exact lC, fun h => ne (by rw [q, no _ e2 h])⟩
    · right; exact ⟨fun h => ne (by rw [q, no _ e1 h]), by rw [q]; exact lC⟩
  have key := Lab.sum D.lab h1 H.toIsHull s l (fun v => by
      show D.w.getD (D.base (l v)) 0 ≤ 0
      refine w0 _ ?_
      have := List.mem_range.mp (mem v)
      unfold base; split_ifs <;> omega) (fun x u e => by
      unfold Lab.tr
      show (if _ then _ else _) = -(if _ then _ else _)
      have cm : rm (D.cl (min (l x) (l u))) (D.cl (max (l x) (l u))) = rm (D.cl (l x)) (D.cl (l u)) := by
        rcases le_total (l x) (l u) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h]; unfold rm; simp only [decide_eq_decide]; constructor <;> (rintro ⟨e, f⟩; exact ⟨e.symm, e ▸ f⟩)
      by_cases h : rm (D.cl (l x)) (D.cl (l u)) = true
      · rw [if_pos (cm.trans h), if_pos (cm.trans h)]
        have q := (rmk.mp h).elim (fun h => mk (Or.inl rfl) rim x u e h.1 h.2) fun h => mk (Or.inr rfl) rim' x u e h.1 h.2
        rcases q with ⟨q, q'⟩ | ⟨q, q'⟩
        · rw [if_pos q, if_neg q']
        · rw [if_neg q, if_pos q', neg_neg]
      · rw [if_neg (fun f => h (cm.symm.trans f)), if_neg (fun f => h (cm.symm.trans f)), neg_zero]) (fun x u y t => by
      refine Lab.of_rows D.ad_rot D.ad_swap rows (mem x) (mem u) (mem y) ?_
      have hub : ∀ {x u y}, T.Tri x u y → (x = z ∨ x = τ z) → rm (D.cl (l u)) (D.cl (l y)) = true := fun {x u y} t hx => by
        rw [rmk]; rcases hx with rfl | rfl
        · exact Or.inl ⟨t.xu, r.rev t.yx⟩
        · exact Or.inr ⟨t.xu, r.rev t.yx⟩
      have cz {v} : D.cl (l v) = 0 ↔ v = z ∨ v = τ z := ⟨fun h => k0.mp (by unfold cl at h; split_ifs at h with q <;> first | exact q | omega), c0'⟩
      unfold ad
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true']
      refine ⟨?_, ?_, ?_⟩
      · unfold okc
        split_ifs with p1 p2 p3
        · exact hub t (cz.mp p1)
        · exact hub t.rot (cz.mp p2)
        · exact hub t.rot.rot (cz.mp p3)
        · rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro h
          rw [Bool.and_eq_true, rmk, rmk] at h
          rcases h with ⟨h | h, h' | h'⟩
          · exact three x u y t ⟨h.1, h.2, h'.2⟩
          · exact a3 h.2 h'.1
          · exact a3 h'.1 h.2
          · exact three' x u y t ⟨h.1, h.2, h'.2⟩
      · by_cases f : D.far = true
        · right
          unfold sep
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro h
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
          have no : ∀ {v w}, D.cl (l v) = 1 → D.cl (l w) = 2 → T.edge v w → False := fun a b e => sp f _ _ (k1 a) (k2 b) e
          rcases h with ⟨(h | h) | h, (h' | h') | h'⟩
          · omega
          · exact no h h' t.xu
          · exact no h h' (r.rev t.yx)
          · exact no h h' (r.rev t.xu)
          · omega
          · exact no h h' t.uy
          · exact no h h' t.yx
          · exact no h h' (r.rev t.uy)
          · omega
        · left; simpa using f
      · by_cases f : D.one = true
        · right
          have nq : ∀ {v w}, v ≠ w → l v = l w → ¬ (D.cl (l v) = 1 ∨ D.cl (l v) = 2) := fun {v w} ne e h => by
            rcases h with h | h
            · have a := k1 h; have b := k1 (e ▸ h)
              rw [l1 a, l1 b] at e; exact dis1 f z (Or.inl rfl) v w a b ne e
            · have a := k2 h; have b := k2 (e ▸ h)
              rw [l2 a, l2 b] at e; exact dis1 f (τ z) (Or.inr rfl) v w a b ne (by omega)
          unfold dif
          rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro h
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
          rcases h with h | h | h
          · exact nq (r.ne t.xu) h.1 h.2
          · exact nq (r.ne t.uy) h.1 h.2
          · exact nq (r.ne t.yx) h.1 h.2
        · left; simpa using f)
    lam (fun v => (if v = z ∨ v = τ z then D.st lam 0 d - M else 0) + (if T.edge z v then a v - M else 0) + (if T.edge (τ z) v then a v - M else 0) + M) fun v => by
      have e : D.lab.st lam (l v) (T.nbr v).card = D.st lam (D.base (l v)) (T.nbr v).card := rfl
      rw [e]
      by_cases p : v = z ∨ v = τ z
      · have n1 : ¬ T.edge z v := fun q => a1 q p
        have n2 : ¬ T.edge (τ z) v := fun q => a2 q p
        have dv : (T.nbr v).card = d := by rcases p with e | e <;> rw [e]; exacts [hd, (H.degree z).trans hd]
        rw [if_pos p, if_neg n1, if_neg n2, l0 p, dv]
        have : D.base 0 = 0 := by unfold base; rw [if_pos (Nat.zero_le _)]
        rw [this]; linarith
      by_cases q : T.edge z v
      · have n2 : ¬ T.edge (τ z) v := fun f => a3 q f
        have k := hU v (Or.inl q)
        rw [if_neg p, if_pos q, if_neg n2, l1 q]
        have : D.base (κ v) = κ v := by unfold base; rw [if_pos k.2]
        rw [this]; linarith [ha v (Or.inl q)]
      by_cases q' : T.edge (τ z) v
      · have k := hU v (Or.inr q')
        rw [if_neg p, if_neg q, if_pos q', l2 q']
        have : D.base (D.m + κ v) = κ v := by unfold base; rw [if_neg (by omega)]; omega
        rw [this]; linarith [ha v (Or.inr q')]
      · have o : ¬ (T.edge z v ∨ T.edge (τ z) v) := not_or.mpr ⟨q, q'⟩
        rw [if_neg p, if_neg q, if_neg q', l3 p o]
        have : D.base (2 * D.m + 1 + κ v) = D.m + 1 + κ v := by unfold base; rw [if_neg (by omega)]; omega
        rw [this]; linarith [hM v p o]
  have s1 : ∑ v, (if v = z ∨ v = τ z then D.st lam 0 d - M else 0) = 2 * (D.st lam 0 d - M) := by
    rw [← sum_filter]
    have : (univ.filter fun v => v = z ∨ v = τ z) = {z, τ z} := by ext v; simp
    rw [this, sum_pair zt]; ring
  have s2 (C : Fin N) : ∑ v, (if T.edge C v then a v - M else 0) = ∑ v ∈ T.nbr C, a v - (T.nbr C).card * M := by
    rw [← sum_filter]
    have : (univ.filter fun v => T.edge C v) = T.nbr C := by ext v; simp [mem_nbr]
    rw [this, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2, s2, H.degree, hd, H.map.sum_nbr H.anti.inv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  rw [sum_add_distrib]
  linarith

/-- the inequalities between integers: labels 1, 2 for neighbours and 3, 4 for others of degree at most 5, at least 6 -/
def Num (N : ℕ) (lam mU M : ℤ) (lo hi d : ℕ) : Prop :=
  D.m = 2 ∧ D.one = false ∧ (∀ i < 5, D.w.getD i 0 ≤ 0) ∧ (∀ e ≤ hi, lo ≤ e → mU * 10 ^ 6 ≤ D.st lam (if e < 6 then 1 else 2) e ∧ M * 10 ^ 6 ≤ D.st lam (if e < 6 then 3 else 4) e) ∧
    12 * lam * 10 ^ 6 < 2 * D.st lam 0 d + (2 * d * mU + (N - 2 - 2 * d) * M) * 10 ^ 6
instance (N : ℕ) (lam mU M : ℤ) (lo hi d : ℕ) : Decidable (D.Num N lam mU M lo hi d) := by unfold Num; infer_instance

/-- **No vertex has the degree `d`**, with labels for low and high degree -/
theorem no_degree (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {lam mU M : ℤ} {lo hi d : ℕ} (num : D.Num N lam mU M lo hi d) (rows : ∀ r ∈ D.rows 2, Holds c0 r)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) {z : Fin N}
    (rim : ∀ x u, T.edge z x → T.edge z u → T.edge x u → T.turn x u = z ∨ T.turn u x = z) (three : ∀ x u y, T.Tri x u y → ¬ (T.edge z x ∧ T.edge z u ∧ T.edge z y))
    (sp : D.far = true → ∀ x u, T.edge z x → T.edge (τ z) u → ¬ T.edge x u) : (T.nbr z).card ≠ d := by
  classical
  intro hd
  obtain ⟨m2, o1, w0, low, tot⟩ := num
  by_cases hb : ∃ v, T.edge z v ∨ T.edge (τ z) v
  swap
  · have := H.reg.degree z
    obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (T.nbr z).card)
    exact hb ⟨v, Or.inl (mem_nbr.mp hv)⟩
  let κ : Fin N → ℕ := fun v => (if T.edge z v ∨ T.edge (τ z) v then 1 else 0) + if (T.nbr v).card < 6 then 0 else 1
  have q := D.sum h0 h1 h2 H s hd rim three sp κ (fun f => absurd f (by rw [o1]; decide)) (k := 2) (fun v e => by simp only [κ, if_pos e, m2]; split_ifs <;> omega) (fun v _ e => by simp only [κ, if_neg e]; split_ifs <;> omega) rows
    (fun i hi => w0 i (by omega)) lam (M * 10 ^ 6) (fun _ => mU * 10 ^ 6) (fun v e => by
      have := (low _ (deg v).2 (deg v).1).1
      simp only [κ, if_pos e]
      by_cases c : (T.nbr v).card < 6
      · rw [if_pos c] at this ⊢; exact this
      · rw [if_neg c] at this ⊢; exact this) fun v _ e => by
      have := (low _ (deg v).2 (deg v).1).2
      simp only [κ, if_neg e, m2]
      by_cases c : (T.nbr v).card < 6
      · rw [if_pos c] at this ⊢; exact this
      · rw [if_neg c] at this ⊢; exact this
  rw [sum_const, hd, nsmul_eq_mul] at q
  push_cast at q
  linarith

/-- the neighbours of a vertex of degree 3 are not adjacent to those of its antipode -/
theorem far_three (h0 : 0 ≤ c0) (h2 : 1 ≤ 2 * c0 ^ 2) (H : IsHullA τ T c0 Y R g) {z : Fin N} (h3 : (T.nbr z).card = 3) (x u : Fin N) (hx : T.edge z x) (hu : T.edge (τ z) u) : ¬ T.edge x u := fun e => by
  have hu' : T.edge z (τ u) := H.edge_swap.mpr hu
  by_cases q : x = τ u
  · exact H.not_tau h0 h2 u (H.reg.rev (q ▸ e))
  · exact H.not_both h0 h2 e (H.reg.link_adj h3 hx hu' q)

/-- **No vertex of degree 3** -/
theorem no_three (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) (hN : 5 ≤ N) {lam mU M : ℤ} {lo hi : ℕ} (num : D.Num N lam mU M lo hi 3) (rows : ∀ r ∈ D.rows 2, Holds c0 r)
    (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ hi) (z : Fin N) : (T.nbr z).card ≠ 3 := fun h3 =>
  D.no_degree h0 h1 h2 num rows H s deg (fun _ _ a b e => H.reg.rim_three h3 a b e) (fun _ _ _ t => H.toIsHull.three_link hN h3 t) (fun _ => far_three h0 h2 H h3) h3

end HubL
end Lines
#print axioms Lines.HubL.sum
#print axioms Lines.HubL.no_three

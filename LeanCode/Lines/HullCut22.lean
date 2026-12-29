import Lines.CertRegionAbs
import Lines.TriSys
import Tammes.GeoClique

/-! # The convexity cut

`a b` is an edge of the hull, `a b u` and `b a v` are its two faces. The plane of the first face supports the hull, so `v` lies below it. This gives
`min (⟪u,a⟫ + ⟪u,b⟫) (⟪v,a⟫ + ⟪v,b⟫) ≤ 1 + ⟪a,b⟫`: a lower end for the product of the edge from the lower ends of the four other sides.
It holds with equality when `a u b v` is a parallelogram with a circumcircle (for instance a square), where the triangulation with the other diagonal has the same points.
`Conv`: the cut for all edges of a triangulation; `NoneInC`: no configuration in the cell that satisfies all cuts; `outs_cellsC`: `outs_cells` with this weaker hypothesis. -/

noncomputable section
open scoped RealInnerProductSpace
namespace Tammes
open Hull27 CertK

/-- the Gram determinant of `a b y` and `a b n` -/
theorem gram_det (a b y n : V) : det3 a b y * det3 a b n =
    ⟪a, a⟫ * (⟪b, b⟫ * ⟪y, n⟫ - ⟪b, n⟫ * ⟪y, b⟫) - ⟪a, b⟫ * (⟪a, b⟫ * ⟪y, n⟫ - ⟪b, n⟫ * ⟪y, a⟫) + ⟪a, n⟫ * (⟪a, b⟫ * ⟪y, b⟫ - ⟪b, b⟫ * ⟪y, a⟫) := by
  simp only [Turn.inner_c, det3]; ring

/-- the cut for five vectors: `n` is the normal of the face `a b u`, and `v` lies below its plane -/
theorem cut_vec {a b u v n : V} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {e r : ℝ} (he : e = 1 ∨ e = -1) (r0 : 0 < r) (na : ⟪n, a⟫ = r) (nb : ⟪n, b⟫ = r) (nu : ⟪n, u⟫ = r) (nv : ⟪n, v⟫ ≤ r)
    (p1 : ⟪a, b⟫ < 1) (d1 : 0 < e * det3 a b u) (d2 : 0 < e * det3 b a v) : min (⟪u, a⟫ + ⟪u, b⟫) (⟪v, a⟫ + ⟪v, b⟫) ≤ 1 + ⟪a, b⟫ := by
  have aa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have bb : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have p0 : 0 ≤ 1 + ⟪a, b⟫ := by
    have := abs_real_inner_le_norm a b
    rw [ha, hb, one_mul] at this
    linarith [(abs_le.mp this).1]
  have gu := gram_det a b u n
  have gv := gram_det a b v n
  rw [aa, bb, real_inner_comm n a, real_inner_comm n b, na, nb] at gu gv
  rw [real_inner_comm n u, nu] at gu
  rw [real_inner_comm n v] at gv
  have fl : det3 b a v = - det3 a b v := by unfold det3; ring
  rw [fl] at d2
  have ee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  generalize ⟪a, b⟫ = p at *
  generalize ⟪n, v⟫ = q at *
  generalize ⟪u, a⟫ = ua at *
  generalize ⟪u, b⟫ = ub at *
  generalize ⟪v, a⟫ = va at *
  generalize ⟪v, b⟫ = vb at *
  generalize det3 a b n = D at *
  generalize det3 a b u = du at *
  generalize det3 a b v = dv at *
  -- the weights `z1 = e du`, `z2 = - e dv`
  have key : (1 - p) * ((1 + p) * ((e * -dv) * r + (e * du) * q)) = (1 - p) * (r * ((e * -dv) * (ua + ub) + (e * du) * (va + vb))) := by
    linear_combination (e * dv) * gu - (e * du) * gv
  have key := mul_left_cancel₀ (by linarith : (1 - p) ≠ 0) key
  by_contra h
  rw [not_le, lt_min_iff] at h
  have h1 := mul_lt_mul_of_pos_left h.1 d2
  have h2 := mul_lt_mul_of_pos_left h.2 d1
  have h3 : (1 + p) * ((e * -dv) * r + (e * du) * q) ≤ (1 + p) * ((e * -dv) * r + (e * du) * r) :=
    mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left nv d1.le]) p0
  have h4 : r * ((e * -dv) * (1 + p) + (e * du) * (1 + p)) < r * ((e * -dv) * (ua + ub) + (e * du) * (va + vb)) := mul_lt_mul_of_pos_left (by linarith) r0
  rw [key] at h3
  linarith

/-- **the convexity cut** at the edge `x u` of the hull -/
theorem Metric.cut {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (M : Metric T c0 Y R g) (nY : ∀ i, ‖Y i‖ = 1) {x u y z : Fin N} (t : T.Tri x u y)
    (s : T.Tri u x z) : min (⟪Y y, Y x⟫ + ⟪Y y, Y u⟫) (⟪Y z, Y x⟫ + ⟪Y z, Y u⟫) ≤ 1 + ⟪Y x, Y u⟫ := by
  obtain ⟨n, -, a, b, c, d⟩ := M.plane x u t.xu
  obtain ⟨e, he, o⟩ := M.ori
  have o1 := o _ _ t.xu
  have o2 := o _ _ s.xu
  rw [t.a.next] at o1 c
  rw [s.a.next] at o2
  have r0 : 0 < Real.cos (R x u) := Real.cos_pos_of_mem_Ioo ⟨by linarith [M.R_pos x u t.xu, Real.pi_pos], M.R_lt x u t.xu⟩
  refine cut_vec (nY x) (nY u) he r0 a b c (d z) ?_ o1 o2
  rw [M.prod x u t.xu]
  have s1 := Real.sin_pos_of_pos_of_lt_pi (M.R_pos x u t.xu) (by linarith [M.R_lt x u t.xu, Real.pi_pos])
  have s2 := Real.sin_pos_of_pos_of_lt_pi (M.g_pos x u t.xu) (M.g_lt x u t.xu)
  have := pow_pos (mul_pos s1 s2) 2
  linarith

/-- the points `Y` satisfy the cut at every edge of the triangulation `M` -/
def Conv {N : ℕ} (M : List (Triple N)) (Y : Fin N → V) : Prop :=
  ∀ a b u v, HasT M a b u → HasT M b a v → min (⟪Y u, Y a⟫ + ⟪Y u, Y b⟫) (⟪Y v, Y a⟫ + ⟪Y v, Y b⟫) ≤ 1 + ⟪Y a, Y b⟫

theorem Metric.conv_of {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (M : Metric T c0 Y R g) (nY : ∀ i, ‖Y i‖ = 1) {t : List (Triple N)} {s : Equiv.Perm (Fin N)}
    (S : Shows T s t) : Conv t (Y ∘ s) := fun _ _ _ _ h1 h2 => M.cut nY (HasT.tri S h1) (HasT.tri S h2)

theorem HasT.of_maps {N : ℕ} {t t' : List (Triple N)} {P : Fin N → Fin N} (m : ∀ f ∈ t, HasT t' (P f.1) (P f.2.1) (P f.2.2)) {a b c : Fin N} (h : HasT t a b c) : HasT t' (P a) (P b) (P c) := by
  rcases h with h | h | h
  · exact m _ h
  · rcases m _ h with k | k | k
    · exact .inr (.inl k)
    · exact .inr (.inr k)
    · exact .inl k
  · rcases m _ h with k | k | k
    · exact .inr (.inr k)
    · exact .inl k
    · exact .inr (.inl k)
end Tammes

namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
variable {n N F G : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- there is no configuration with coherence at most `c` in the cell `B` that satisfies the convexity cuts of `M` -/
def NoneInC (h : N = n + n) (c : ℝ) (q : ℕ) (M : List (Triple N)) (B : List (Rg N)) : Prop :=
  ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodI fun _ _ => 0) (lift h Z) → Conv M (lift h Z) → False

theorem NoneIn.conv {c : ℝ} {q : ℕ} {M : List (Triple N)} {B : List (Rg N)} (k : NoneIn h c q M B) : NoneInC h c q M B := fun Z s r _ => k Z s r

/-- `Cfg.near_region` together with the convexity cuts -/
theorem Cfg.near_regionC {Z : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) (nX : ∀ i, ‖lift h X i‖ = 1) {v w : ℕ} (iso : isoQ n F G v w = true) {B : List (Rg N)}
    {q : ℕ} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} (hc : c0 = (cn : ℝ) / cd) (e : regQ n EL B q cn cd tp w Z = true) :
    ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ NearR B q (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) (lift h X ∘ ρ) ∧ Conv (full h (triQ N n G)) (lift h X ∘ ρ) := by
  unfold regQ at e
  rw [Bool.and_eq_true] at e
  obtain ⟨e0, e2⟩ := e
  obtain ⟨hd, hn, dd0⟩ := of_decide_eq_true e0
  obtain ⟨T, R, g, S, Sh, Bx⟩ := C
  obtain ⟨ρ, c, h3, _, m2⟩ := isoQ_sound h iso
  have fv : ∀ x : Fin N, fin N x.1 = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  have wv : ∀ x : Fin N, ρ.symm x = fin N (ap n w x.1) := fun x => by
    have := (h3 x.1 (by have := x.2; omega)).1
    rwa [fv] at this
  refine ⟨ρ.symm.trans s, c.symm.trans S.comm, ⟨fun r hr => ?_, ?_⟩, fun a b u v h1 h2 => ?_⟩
  · have k0 := List.all_eq_true.mp e2 r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at k0
    obtain ⟨a, b1, b2⟩ := k0
    have d := dartQ_sound a
    have k := Bx _ d.lt
    rw [d.xe_eq h S.comm, ← wv, ← wv] at k
    rw [hc] at k
    have dd1 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast dd0
    have a1 := above_ok hd hn dd1 b1 k
    refine ⟨by push_cast at a1; exact a1, fun u => ?_⟩
    have a2 := below_ok hd hn dd1 (b2.resolve_left (by rw [u]; decide)) k
    push_cast at a2; exact a2
  · obtain ⟨e, he, o⟩ := S.toMetric.ori
    refine ⟨e, he, fun f hf => ?_⟩
    have k := HasT.tri (s := s) Sh (m2 f hf)
    have := o _ _ k.xu
    rw [k.a.next] at this; exact this
  · exact S.toMetric.conv_of nX Sh _ _ _ _ (HasT.of_maps m2 h1) (HasT.of_maps m2 h2)

/-- the test of the exits -/
def cellsC (n : ℕ) (EL : List (ℕ × ℕ)) (D : List (ℕ × ℕ)) (Cs : List (List (Rg N))) (q : ℕ) (cn cd : ℤ) (Ls : List ℕ) : Bool :=
  Ls.all fun Z => D.any fun d => Cs.any fun B => regQ n EL B q cn cd (fun _ _ => 0) d.2 Z

/-- **A tree whose exits lie in cells without a configuration that satisfies the convexity cuts** excludes the triangulation. -/
theorem outs_cellsC (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {G v w : ℕ} (i0 : isoQ n F G v w = true) {H : ℕ} {D : List (ℕ × ℕ)}
    (iso : (D.all fun d => isoQ n F H d.1 d.2) = true) {Cs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} (e : cellsC n EL D Cs q cn cd Ls = true) (hc : c0 = (cn : ℝ) / cd)
    (u0 : ∀ B ∈ Cs, NoneInC h c0 q (full h (triQ N n H)) B) : SOutL h c0 (full h (triQ N n G)) := fun Y T R g s sep S Sh => by
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t i0 sep S Sh
  obtain ⟨d, hd, e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨ρ, r, near, cv⟩ := C.near_regionC h (lift_sphere h sep.1) (List.all_eq_true.mp iso d hd) hc e'
  rw [r.lift] at near cv
  exact u0 B hB _ (sep.pull (by linarith) r) near cv
end Lines.Pair

/-! ## the cut in the numbers of the edges, for the trees of states -/
namespace Lines.TriS
open Tammes Tammes.CertK Lines Lines.LocK

/-- the triple `x y z` or a rotation of it is in the list -/
def hasB {N : ℕ} (M : List (Triple N)) (x y z : ℕ) : Bool := M.any fun f =>
  (f.1.1 == x && f.2.1.1 == y && f.2.2.1 == z) || (f.1.1 == y && f.2.1.1 == z && f.2.2.1 == x) || (f.1.1 == z && f.2.1.1 == x && f.2.2.1 == y)

theorem hasB_sound {N : ℕ} [NeZero N] {M : List (Triple N)} {x y z : ℕ} (q : hasB M x y z = true) : HasT M (fin N x) (fin N y) (fin N z) := by
  obtain ⟨f, hf, k⟩ := List.any_eq_true.mp q
  have fv : ∀ x : Fin N, fin N x.1 = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  obtain ⟨a, b, c⟩ := f
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  rcases k with (⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> simp only [fv]
  · exact .inl hf
  · exact .inr (.inl hf)
  · exact .inr (.inr hf)

/-- a cut: the labels `p q` of the edge `i`, the third corners `u`, `v` of its two triangles `p q u`, `q p v`, and the edges `a = u p`, `b = u q`, `c = v p`, `d = v q` -/
structure Low where
  p : ℕ
  q : ℕ
  u : ℕ
  v : ℕ
  i : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

/-- the numbers of the cut fit to the triangulation `M` and to the labels `E e` of the edges -/
def lowOk {N : ℕ} (n : ℕ) (E : ℕ → ℕ × ℕ) (M : List (Triple N)) (r : Low) : Bool :=
  Nat.blt r.p (n + n) && Nat.blt r.q (n + n) && Nat.blt r.u (n + n) && Nat.blt r.v (n + n) && hasB M r.p r.q r.u && hasB M r.q r.p r.v
    && same n (E r.i) (r.p, r.q) && same n (E r.a) (r.u, r.p) && same n (E r.b) (r.u, r.q) && same n (E r.c) (r.v, r.p) && same n (E r.d) (r.v, r.q)

/-- **The step `low`**: `Y` satisfies the convexity cuts of `M`, `Z` is `Y` with labels in `ℕ`, `x e` is the product of the edge `e`. -/
theorem low_of {N n : ℕ} [NeZero N] {M : List (Triple N)} {Y : Fin N → V} (cv : Conv M Y) {Z : ℕ → V} (hZ : ∀ i < n + n, Z i = Y (fin N i)) (neg : ∀ i < n + n, Z (mate n i) = -Z i)
    {E : ℕ → ℕ × ℕ} {r : Low} (ok : lowOk n E M r = true) :
    min (Loc.K.ip Z (E r.a).1 (E r.a).2 + Loc.K.ip Z (E r.b).1 (E r.b).2) (Loc.K.ip Z (E r.c).1 (E r.c).2 + Loc.K.ip Z (E r.d).1 (E r.d).2) - 1 ≤ Loc.K.ip Z (E r.i).1 (E r.i).2 := by
  simp only [lowOk, Bool.and_eq_true, Nat.blt_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p, q⟩, u⟩, v⟩, t1⟩, t2⟩, i⟩, a⟩, b⟩, c⟩, d⟩ := ok
  rw [same_ip neg i p q, same_ip neg a u p, same_ip neg b u q, same_ip neg c v p, same_ip neg d v q]
  have := cv _ _ _ _ (hasB_sound t1) (hasB_sound t2)
  rw [← hZ _ p, ← hZ _ q, ← hZ _ u, ← hZ _ v] at this
  exact sub_le_iff_le_add'.mpr this

/-- the cuts of all edges of a map: `W` the labels `(p, q, u, v)`, `L` the edges `(i, a, b, c, d)` -/
def lowQ {N : ℕ} (n : ℕ) (E : ℕ → ℕ × ℕ) (M : List (Triple N)) : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | w :: W, r :: L => lowOk n E M ⟨w.1, w.2.1, w.2.2.1, w.2.2.2, r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2⟩ && lowQ n E M W L
  | _, [] => true
  | [], _ :: _ => false

/-- the conclusion is `CutQ x q` of `Lines/TriWalk.lean` -/
theorem lowQ_sound {N n : ℕ} [NeZero N] {M : List (Triple N)} {Y : Fin N → V} (cv : Conv M Y) {Z : ℕ → V} (hZ : ∀ i < n + n, Z i = Y (fin N i)) (neg : ∀ i < n + n, Z (mate n i) = -Z i)
    {E : ℕ → ℕ × ℕ} {x : ℕ → ℝ} (hx : ∀ e, x e = Loc.K.ip Z (E e).1 (E e).2) : ∀ {W : List (ℕ × ℕ × ℕ × ℕ)} {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)}, lowQ n E M W L = true →
      ∀ q ∈ L, min (x q.2.1 + x q.2.2.1) (x q.2.2.2.1 + x q.2.2.2.2) ≤ 1 + x q.1
  | w :: W, r :: L, k, q, hq => by
    simp only [lowQ, Bool.and_eq_true] at k
    rcases List.mem_cons.mp hq with rfl | hq
    · have := low_of cv hZ neg k.1
      simp only [hx]
      linarith
    · exact lowQ_sound cv hZ neg hx k.2 q hq
  | _, [], _, q, hq => by cases hq
  | [], _ :: _, k, _, _ => by simp [lowQ] at k
end Lines.TriS
#print axioms Lines.TriS.lowQ_sound
#print axioms Lines.Pair.outs_cellsC
#print axioms Tammes.Metric.cut

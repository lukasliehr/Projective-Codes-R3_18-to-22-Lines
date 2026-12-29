import Lines.Ess3Cfg
import Lines.Low3Tot

/-! # No antipodal path of three edges, with classes for the vertices outside the ring

The ring of six vertices is chosen with the smallest sum of its edges. If `v` outside is the corner of two tiles `v a m`, `v m b` at the ring, the path through `v` instead of `m` is antipodal too, so
`x (a m) + x (m b) ≤ x (a v) + x (v b)` (`short`). `short_sum`: the charges `L` on the ring, `L - K` on the edges of such tiles and `K` on their outer sides are together at least `L` times the sum of the
ring. `no_ring`: the theorem from the test `Low3.tiles`. -/

noncomputable section
namespace Lines.Ess3
open Finset Tammes Hull27 Hull27.Atlas
open Lines.Low3 (Sys Dat knd odd Cfg labOK form tiles starOK sum_dart_revR affine ex_symm)
open Tammes.CertK.Blk (Bk Good)
open scoped Classical RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {C : Finset (Fin N)} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-! ### The hexagon -/
section hexagon
variable (H : IsHullA τ T c0 Y R g) (h0 : 0 ≤ c0) (h1 : 1 ≤ 2 * c0 ^ 2)
include H h0 h1

theorem hex_tri {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) :
    ∀ x ∈ hex τ a b c, ∀ u ∈ hex τ a b c, ∀ y ∈ hex τ a b c, T.edge x u → T.edge u y → T.edge y x → False := by
  refine H.hex_all (P := fun x => ∀ u ∈ hex τ a b c, ∀ y ∈ hex τ a b c, T.edge x u → T.edge u y → T.edge y x → False) ab bc ca ?_
  intro a' b' c' e1 e2 e3 q u hu y hy xu uy yx
  rw [← q] at hu hy
  have k1 := (H.hex_nbr h0 h1 e1 e2 e3 hu).mp xu
  have k2 := (H.hex_nbr h0 h1 e1 e2 e3 hy).mp (H.reg.rev yx)
  have ne := H.reg.ne uy
  have both := H.not_both h0 h1 e2
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rw [k1, k2] at uy ne
  · exact ne rfl
  · exact both uy
  · exact both (H.reg.rev uy)
  · exact ne rfl

/-- a vertex has at most three neighbours on the ring: no two of them are antipodal -/
theorem hex_three {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a)) (v : Fin N) : ((T.nbr v).filter (· ∈ hex τ a b c)).card ≤ 3 := by
  have inv : ∀ u ∈ hex τ a b c, τ u ∈ hex τ a b c := fun u hu => by
    simp only [hex, mem_insert, mem_singleton] at hu ⊢
    rcases hu with h | h | h | h | h | h <;> rw [h] <;> simp [H.anti.inv]
  set F := (T.nbr v).filter (· ∈ hex τ a b c) with hF
  have dis : Disjoint F (F.image τ) := by
    rw [disjoint_left]
    intro u hu hu'
    obtain ⟨w, hw, e⟩ := mem_image.mp hu'
    have e1 := mem_nbr.mp (mem_filter.mp hu).1
    have e2 := mem_nbr.mp (mem_filter.mp hw).1
    rw [← e] at e1
    exact H.not_both h0 h1 e2 e1
  have sub : F ∪ F.image τ ⊆ hex τ a b c := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨w, hw, e⟩ := mem_image.mp h
      rw [← e]; exact inv w (mem_filter.mp hw).2
  have k := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ τ.injective, H.hex_card h0 h1 ab bc ca] at k
  omega

/-- the ring with the smallest sum of `f`: a detour through a vertex outside is not shorter -/
theorem short {f : Fin N → Fin N → ℝ} (sy : ∀ x u, f u x = f x u) (an : ∀ x u, f (τ x) (τ u) = f x u) {a b c : Fin N} (ab : T.edge a b) (bc : T.edge b c) (ca : T.edge c (τ a))
    (least : ∀ a' b' c', T.edge a' b' → T.edge b' c' → T.edge c' (τ a') → f a b + f b c + f c (τ a) ≤ f a' b' + f b' c' + f c' (τ a')) :
    ∀ m ∈ hex τ a b c, ∀ p ∈ hex τ a b c, ∀ q ∈ hex τ a b c, T.edge p m → T.edge m q → p ≠ q → ∀ v, T.edge p v → T.edge v q → f p m + f m q ≤ f p v + f v q := by
  refine H.hex_all (P := fun m => ∀ p ∈ hex τ a b c, ∀ q ∈ hex τ a b c, T.edge p m → T.edge m q → p ≠ q → ∀ v, T.edge p v → T.edge v q → f p m + f m q ≤ f p v + f v q) ab bc ca ?_
  intro m b' c' e1 e2 e3 same p hp q hq pm mq pq v pv vq
  have t1 := H.hex_total h0 h1 ab bc ca f sy an
  have t2 := H.hex_total h0 h1 e1 e2 e3 f sy an
  rw [same, t1] at t2
  rw [← same] at hp hq
  have k : f (τ c') m = f c' (τ m) := by rw [← an c' (τ m), H.anti.inv]
  have core : ∀ v, T.edge (τ c') v → T.edge v b' → f (τ c') m + f m b' ≤ f (τ c') v + f v b' := fun v x1 x2 => by
    have l := least (τ c') v b' x1 x2 (by rw [H.anti.inv]; exact e2)
    rw [H.anti.inv] at l
    linarith
  have k1 := (H.hex_nbr h0 h1 e1 e2 e3 hp).mp (H.reg.rev pm)
  have k2 := (H.hex_nbr h0 h1 e1 e2 e3 hq).mp mq
  rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2
  · exact absurd (k1.trans k2.symm) pq
  · rw [k1] at pv ⊢; rw [k2] at vq ⊢
    have := core v (H.reg.rev vq) (H.reg.rev pv)
    rw [sy m b', sy (τ c') m, sy v b', sy (τ c') v]; linarith
  · rw [k1] at pv ⊢; rw [k2] at vq ⊢
    exact core v pv vq
  · exact absurd (k1.trans k2.symm) pq
end hexagon

/-! ### The charges on the ring and beside it -/
section charges
variable (r : T.Regular) (K : Ring T C)
include r K

theorem code_one {x u : Fin N} : code T C x u = 1 ↔ x ∈ C ∧ u ∈ C ∧ (fan T C (T.turn x u)).card = 2 := by
  by_cases hx : x ∈ C <;> by_cases hu : u ∈ C
  · rw [code_cc hx hu]
    by_cases h : (fan T C (T.turn x u)).card = 2
    · rw [if_pos h]; exact ⟨fun _ => ⟨hx, hu, h⟩, fun _ => rfl⟩
    · rw [if_neg h]; exact ⟨fun q => absurd q (by decide), fun q => absurd q.2.2 h⟩
  · refine ⟨fun h => ?_, fun h => absurd h.2.1 hu⟩
    rw [code_co hx hu] at h
    rcases sp_mem (fan T C u).card (T.turn x u ∈ C) (T.turn u x ∈ C) with e | e | e | e | e | e <;> rw [e] at h <;> exact absurd h (by decide)
  · refine ⟨fun h => ?_, fun h => absurd h.1 hx⟩
    rw [code_oc hx hu] at h
    rcases sp_mem (fan T C x).card (T.turn x u ∈ C) (T.turn u x ∈ C) with e | e | e | e | e | e <;> rw [e] at h <;> exact absurd h (by decide)
  · refine ⟨fun h => ?_, fun h => absurd h.1 hx⟩
    rw [code_oo hx hu] at h; exact absurd h (by decide)

omit r K in
theorem sp_four {k : ℕ} {L R : Prop} : sp k L R = 4 ↔ k = 2 ∧ L ∧ ¬ R := by
  by_cases h : L <;> by_cases q : R
  · rw [sp_TT h q]; exact ⟨fun e => absurd e (by decide), fun e => absurd q e.2.2⟩
  · have : sp k L R = if k = 2 then 4 else 2 := by unfold sp; rw [if_pos h, if_neg q]
    rw [this]
    by_cases e : k = 2
    · rw [if_pos e]; exact ⟨fun _ => ⟨e, h, q⟩, fun _ => rfl⟩
    · rw [if_neg e]; exact ⟨fun z => absurd z (by decide), fun z => absurd z.1 e⟩
  · refine ⟨fun e => ?_, fun e => absurd e.2.1 h⟩
    rcases sp_F k R h with z | z | z <;> rw [z] at e <;> exact absurd e (by decide)
  · refine ⟨fun e => ?_, fun e => absurd e.2.1 h⟩
    rcases sp_F k R h with z | z | z <;> rw [z] at e <;> exact absurd e (by decide)

variable (three : ∀ v, v ∉ C → ((T.nbr v).filter (· ∈ C)).card ≤ 3) (tri : ∀ x ∈ C, ∀ u ∈ C, ∀ y ∈ C, T.edge x u → T.edge u y → T.edge y x → False)
include three tri

/-- around a vertex `v`: the outer sides of the two tiles are together at least as long as the two edges of the ring -/
theorem around {X : Fin N → Fin N → ℝ} (sy : ∀ x u, X u x = X x u)
    (sh : ∀ m ∈ C, ∀ p ∈ C, ∀ q ∈ C, T.edge p m → T.edge m q → p ≠ q → ∀ v, T.edge p v → T.edge v q → X p m + X m q ≤ X p v + X v q) (v : Fin N) :
    ∑ w ∈ T.nbr v, (if code T C w (T.turn v w) = 1 then X w (T.turn v w) else 0) ≤
      ∑ w ∈ T.nbr v, (if v ∉ C ∧ code T C v w = 4 then X v w else 0) + ∑ w ∈ T.nbr v, (if w ∈ C ∧ code T C w v = 4 then X w v else 0) := by
  have next : ∀ w, T.edge v w → T.turn w (T.turn v w) = v := fun w e => (r.corner e).b.next
  by_cases h : (fan T C v).card = 2
  swap
  · -- all terms are zero
    have z1 : ∀ w ∈ T.nbr v, (if code T C w (T.turn v w) = 1 then X w (T.turn v w) else 0) = 0 := fun w hw =>
      if_neg fun q => h (by have := ((code_one r K).mp q).2.2; rwa [next w (mem_nbr.mp hw)] at this)
    have z2 : ∀ w ∈ T.nbr v, (if v ∉ C ∧ code T C v w = 4 then X v w else 0) = 0 := fun w _ => if_neg fun ⟨hv, q⟩ => by
      by_cases hw : w ∈ C
      · rw [code_oc hv hw] at q; exact h (sp_four.mp q).1
      · rw [code_oo hv hw] at q; exact absurd q (by decide)
    have z3 : ∀ w ∈ T.nbr v, (if w ∈ C ∧ code T C w v = 4 then X w v else 0) = 0 := fun w _ => if_neg fun ⟨hw, q⟩ => by
      by_cases hv : v ∈ C
      · rw [code_cc hw hv] at q; split_ifs at q <;> exact absurd q (by decide)
      · rw [code_co hw hv] at q; exact h (sp_four.mp q).1
    rw [sum_eq_zero z1, sum_eq_zero z2, sum_eq_zero z3, add_zero]
  have hv : v ∉ C := fun hv => by rw [fan_ring r K hv, card_empty] at h; exact absurd h (by decide)
  obtain ⟨a, m, b, ea, tm, tb, em, eb, ca, cm, cb, am, mb, ab, all⟩ := shape2 r three tri hv h
  have e2 : ∀ w ∈ T.nbr v, (if v ∉ C ∧ code T C v w = 4 then X v w else 0) = if w = a then X v a else 0 := fun w hw => by
    by_cases q : w = a
    · obtain ⟨L, R', -⟩ := all a ea ca
      have : code T C v a = 4 := by rw [code_oc hv ca, sp_four]; exact ⟨h, L.mpr (Or.inl rfl), fun z => (R'.mp z).elim am ab⟩
      rw [q, if_pos ⟨hv, this⟩, if_pos rfl]
    · rw [if_neg q]
      refine if_neg fun ⟨_, z⟩ => ?_
      by_cases hc : w ∈ C
      · obtain ⟨L, R', -⟩ := all w (mem_nbr.mp hw) hc
        rw [code_oc hv hc, sp_four] at z
        rcases L.mp z.2.1 with k | k
        · exact q k
        · exact z.2.2 (R'.mpr (Or.inl k))
      · rw [code_oo hv hc] at z; exact absurd z (by decide)
  have e3 : ∀ w ∈ T.nbr v, (if w ∈ C ∧ code T C w v = 4 then X w v else 0) = if w = b then X b v else 0 := fun w hw => by
    by_cases q : w = b
    · obtain ⟨L, R', -⟩ := all b eb cb
      have : code T C b v = 4 := by rw [code_co cb hv, sp_four]; exact ⟨h, R'.mpr (Or.inr rfl), fun z => (L.mp z).elim ab.symm mb.symm⟩
      rw [q, if_pos ⟨cb, this⟩, if_pos rfl]
    · rw [if_neg q]
      refine if_neg fun ⟨hc, z⟩ => ?_
      obtain ⟨L, R', -⟩ := all w (mem_nbr.mp hw) hc
      rw [code_co hc hv, sp_four] at z
      rcases R'.mp z.2.1 with k | k
      · exact z.2.2 (L.mpr (Or.inr k))
      · exact q k
  have e1 : ∀ w ∈ T.nbr v, (if code T C w (T.turn v w) = 1 then X w (T.turn v w) else 0) = (if w = a then X a m else 0) + if w = m then X m b else 0 := fun w hw => by
    have ew := mem_nbr.mp hw
    by_cases q : w = a
    · have : code T C a m = 1 := (code_one r K).mpr ⟨ca, cm, by rw [← tm, next a ea]; exact h⟩
      rw [q, tm, if_pos this, if_pos rfl, if_neg am, add_zero]
    by_cases q' : w = m
    · have : code T C m b = 1 := (code_one r K).mpr ⟨cm, cb, by rw [← tb, next m em]; exact h⟩
      rw [q', tb, if_pos this, if_neg am.symm, if_pos rfl, zero_add]
    rw [if_neg q, if_neg q', add_zero]
    refine if_neg fun z => ?_
    obtain ⟨hc, hd, -⟩ := (code_one r K).mp z
    exact ((all w ew hc).1.mp hd).elim q q'
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', sum_ite_eq', if_pos (mem_nbr.mpr ea), if_pos (mem_nbr.mpr em), if_pos (mem_nbr.mpr ea),
    if_pos (mem_nbr.mpr eb)]
  have am' : T.edge a m := by rw [← tm]; exact (r.corner ea).uy
  have mb' : T.edge m b := by rw [← tb]; exact (r.corner em).uy
  have k := sh m cm a ca b cb am' mb' ab v (r.rev ea) eb
  rw [sy v a, sy b v] at k
  exact k

theorem short_sum {X : Fin N → Fin N → ℝ} (sy : ∀ x u, X u x = X x u)
    (sh : ∀ m ∈ C, ∀ p ∈ C, ∀ q ∈ C, T.edge p m → T.edge m q → p ≠ q → ∀ v, T.edge p v → T.edge v q → X p m + X m q ≤ X p v + X v q)
    {U : ℕ → ℝ} {L K' : ℝ} (hK : 0 ≤ K') (u0 : U 0 = L) (u1 : U 1 = L - K') (u4 : U 4 = K') (uz : ∀ e, e ≠ 0 → e ≠ 1 → e ≠ 4 → U e = 0) :
    L * ∑ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then X x u else 0) ≤ ∑ x, ∑ u ∈ T.nbr x, U (code T C x u) * X x u := by
  have key : ∀ x u, U (code T C x u) * X x u = L * (if x ∈ C ∧ u ∈ C then X x u else 0) +
      K' * ((if x ∉ C ∧ code T C x u = 4 then X x u else 0) + (if x ∈ C ∧ code T C x u = 4 then X x u else 0) - if code T C x u = 1 then X x u else 0) := by
    intro x u
    by_cases hx : x ∈ C <;> by_cases hu : u ∈ C
    · have e1 : (if x ∈ C ∧ u ∈ C then X x u else 0) = X x u := if_pos ⟨hx, hu⟩
      have e2 : (if x ∉ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => h.1 hx
      have : code T C x u = 0 ∨ code T C x u = 1 := by rw [code_cc hx hu]; split_ifs <;> simp
      have e3 : (if x ∈ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => by
        have h2 := h.2
        rcases this with q | q <;> rw [q] at h2 <;> exact absurd h2 (by decide)
      rw [e1, e2, e3]
      rcases this with q | q
      · have e4 : (if code T C x u = 1 then X x u else 0) = 0 := if_neg fun h => by rw [q] at h; exact absurd h (by decide)
        rw [e4, q, u0]; ring
      · have e4 : (if code T C x u = 1 then X x u else 0) = X x u := if_pos q
        rw [e4, q, u1]; ring
    · have e1 : (if x ∈ C ∧ u ∈ C then X x u else 0) = 0 := if_neg fun h => hu h.2
      have e2 : (if x ∉ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => h.1 hx
      have n1 : code T C x u ≠ 1 := fun q => hu ((code_one r K).mp q).2.1
      have n0 : code T C x u ≠ 0 := by
        rw [code_co hx hu]; rcases sp_mem (fan T C u).card (T.turn x u ∈ C) (T.turn u x ∈ C) with e | e | e | e | e | e <;> rw [e] <;> decide
      have e4 : (if code T C x u = 1 then X x u else 0) = 0 := if_neg n1
      rw [e1, e2, e4]
      by_cases q : code T C x u = 4
      · have e3 : (if x ∈ C ∧ code T C x u = 4 then X x u else 0) = X x u := if_pos ⟨hx, q⟩
        rw [e3, q, u4]; ring
      · have e3 : (if x ∈ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => q h.2
        rw [e3, uz _ n0 n1 q]; ring
    · have e1 : (if x ∈ C ∧ u ∈ C then X x u else 0) = 0 := if_neg fun h => hx h.1
      have e3 : (if x ∈ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => hx h.1
      have n1 : code T C x u ≠ 1 := fun q => hx ((code_one r K).mp q).1
      have n0 : code T C x u ≠ 0 := by
        rw [code_oc hx hu]; rcases sp_mem (fan T C x).card (T.turn x u ∈ C) (T.turn u x ∈ C) with e | e | e | e | e | e <;> rw [e] <;> decide
      have e4 : (if code T C x u = 1 then X x u else 0) = 0 := if_neg n1
      rw [e1, e3, e4]
      by_cases q : code T C x u = 4
      · have e2 : (if x ∉ C ∧ code T C x u = 4 then X x u else 0) = X x u := if_pos ⟨hx, q⟩
        rw [e2, q, u4]; ring
      · have e2 : (if x ∉ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => q h.2
        rw [e2, uz _ n0 n1 q]; ring
    · have q : code T C x u = 10 := code_oo hx hu
      have e1 : (if x ∈ C ∧ u ∈ C then X x u else 0) = 0 := if_neg fun h => hx h.1
      have e2 : (if x ∉ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => by have h2 := h.2; rw [q] at h2; exact absurd h2 (by decide)
      have e3 : (if x ∈ C ∧ code T C x u = 4 then X x u else 0) = 0 := if_neg fun h => hx h.1
      have e4 : (if code T C x u = 1 then X x u else 0) = 0 := if_neg fun h => by rw [q] at h; exact absurd h (by decide)
      rw [e1, e2, e3, e4, q, uz 10 (by decide) (by decide) (by decide)]; ring
  have s1 : ∑ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ u ∈ C then X x u else 0) = ∑ x ∈ C, ∑ u ∈ T.nbr x, (if u ∈ C then X x u else 0) := by
    have : ∀ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ u ∈ C then X x u else 0) = if x ∈ C then ∑ u ∈ T.nbr x, (if u ∈ C then X x u else 0) else 0 := fun x => by
      by_cases hx : x ∈ C <;> simp [hx]
    rw [sum_congr rfl fun x _ => this x, sum_ite_mem, univ_inter]
  have s2 : ∑ v, ∑ w ∈ T.nbr v, (if code T C w (T.turn v w) = 1 then X w (T.turn v w) else 0) = ∑ x, ∑ u ∈ T.nbr x, (if code T C x u = 1 then X x u else 0) :=
    r.sum_dart_turn fun x u => if code T C x u = 1 then X x u else 0
  have s4 : ∑ v, ∑ w ∈ T.nbr v, (if w ∈ C ∧ code T C w v = 4 then X w v else 0) = ∑ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ code T C x u = 4 then X x u else 0) :=
    sum_dart_revR r fun x u => if x ∈ C ∧ code T C x u = 4 then X x u else 0
  have ar := sum_le_sum fun v (_ : v ∈ univ) => around r K three tri sy sh v
  rw [sum_add_distrib, s2, s4] at ar
  have tot : ∑ x, ∑ u ∈ T.nbr x, U (code T C x u) * X x u = L * ∑ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ u ∈ C then X x u else 0) +
      K' * (∑ x, ∑ u ∈ T.nbr x, (if x ∉ C ∧ code T C x u = 4 then X x u else 0) + ∑ x, ∑ u ∈ T.nbr x, (if x ∈ C ∧ code T C x u = 4 then X x u else 0) -
        ∑ x, ∑ u ∈ T.nbr x, if code T C x u = 1 then X x u else 0) := by
    simp only [key, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [tot, s1]
  have := mul_nonneg hK (sub_nonneg.mpr ar)
  linarith
end charges

/-- **No antipodal path of three edges**: `x u y (τ x)` does not exist. `D`: the data (`Lines/Low3K`), `m`: the bounds of the four classes, `E / 2¹⁶` at most the sum of the ring; two inequalities because the
number of vertices of class 2 is between 0 and 6. -/
theorem no_path3 {n : ℕ} {rs ds : List ℕ} {B : List Bk} (good : Good c0 n rs ds B) {D : Dat} (fm : form six D = true) (cut : D.cut.length = 6) (lbs : labOK D degs = true)
    (ok : ∀ i < D.lb.length, tiles B D six i = true) {lam : ℤ} {m : List ℤ} (st : D.lb.all (starOK six lam m) = true) {L K E : ℤ} (hU : D.U = [L, L - K, 0, 0, K]) (L0 : 0 ≤ L) (K0 : 0 ≤ K)
    (hE : (E : ℝ) / 2 ^ 16 ≤ 4 * ((3 * c0 - 3 / 2) / (1 - c0)))
    (n0 : 12 * lam < 6 * m.getD 0 0 + (N - 6) * m.getD 3 0 + 12 * (m.getD 1 0 - m.getD 3 0) + L * E)
    (n6 : 12 * lam < 6 * m.getD 0 0 + (N - 6) * m.getD 3 0 + 12 * (m.getD 1 0 - m.getD 3 0) + L * E + 6 * (m.getD 2 0 - 2 * m.getD 1 0 + m.getD 3 0))
    (h0 : 0 ≤ c0) (hc : c0 < 1) (h1 : 1 ≤ 2 * c0 ^ 2) (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, (T.nbr v).card ≤ 11) {x u y : Fin N} (xu : T.edge x u) (uy : T.edge u y) :
    ¬ T.edge y (τ x) := fun yx => by
  have r := H.reg
  let f : Fin N → Fin N → ℝ := Rows.ex c0 Y
  have sy : ∀ x u, f u x = f x u := fun x u => ex_symm u x
  have an : ∀ x u, f (τ x) (τ u) = f x u := fun x u => by simp only [f, Rows.ex, H.anti.prod]
  -- the smallest path
  obtain ⟨⟨a, b, c⟩, hp, least⟩ := exists_min_image (univ.filter fun p : Fin N × Fin N × Fin N => T.edge p.1 p.2.1 ∧ T.edge p.2.1 p.2.2 ∧ T.edge p.2.2 (τ p.1))
    (fun p => f p.1 p.2.1 + f p.2.1 p.2.2 + f p.2.2 (τ p.1)) ⟨(x, u, y), mem_filter.mpr ⟨mem_univ _, xu, uy, yx⟩⟩
  obtain ⟨-, ab, bc, ca⟩ := mem_filter.mp hp
  have least' : ∀ a' b' c', T.edge a' b' → T.edge b' c' → T.edge c' (τ a') → f a b + f b c + f c (τ a) ≤ f a' b' + f b' c' + f c' (τ a') := fun a' b' c' e1 e2 e3 =>
    least (a', b', c') (mem_filter.mpr ⟨mem_univ _, e1, e2, e3⟩)
  change T.edge a b at ab
  change T.edge b c at bc
  change T.edge c (τ a) at ca
  have rg := H.hex_ring h0 h1 ab bc ca
  have six6 := H.hex_card h0 h1 ab bc ca
  have three := fun v (_ : v ∉ hex τ a b c) => hex_three H h0 h1 ab bc ca v
  have tri := hex_tri H h0 h1 ab bc ca
  have tt := (cfg r three tri rg (c0 := c0) (Y := Y) cut lbs deg).total H.toIsHull s hc good fm rcod_comm ok st
  have su : ∑ v, m.getD (cls T (hex τ a b c) v) 0 = 6 * m.getD 0 0 + (N - 6) * m.getD 3 0 + 12 * (m.getD 1 0 - m.getD 3 0) +
      (dbl T (hex τ a b c)).card * (m.getD 2 0 - 2 * m.getD 1 0 + m.getD 3 0) := cls_sum r three tri rg six6 fun i => m.getD i 0
  have le6 := dbl_le r rg six6
  have len : (L : ℝ) * ∑ x ∈ hex τ a b c, ∑ u ∈ T.nbr x, (if u ∈ hex τ a b c then f x u else 0) ≤ ∑ x, ∑ u ∈ T.nbr x, ((D.U.getD (code T (hex τ a b c) x u) 0 : ℤ) : ℝ) * f x u :=
    short_sum r rg three tri sy (short H h0 h1 sy an ab bc ca least') (U := fun e => ((D.U.getD e 0 : ℤ) : ℝ)) (L := (L : ℝ)) (K' := (K : ℝ)) (by exact_mod_cast K0) (by rw [hU] <;> rfl)
      (by rw [hU]; exact Int.cast_sub L K) (by rw [hU] <;> rfl) (fun e e0 e1 e4 => by
        rw [hU]
        match e, e0, e1, e4 with
        | 0, h, _, _ => exact absurd rfl h
        | 1, _, h, _ => exact absurd rfl h
        | 2, _, _, _ => exact Int.cast_zero
        | 3, _, _, _ => exact Int.cast_zero
        | 4, _, _, h => exact absurd rfl h
        | e + 5, _, _, _ => exact Int.cast_zero)
  rw [H.hex_total h0 h1 ab bc ca f sy an] at len
  -- the sum of the ring
  have cv : 0 < 1 - c0 := by linarith
  have p := H.path3 s.1 h0 h1 ab bc ca
  have S : (3 * c0 - 3 / 2) / (1 - c0) ≤ f a b + f b c + f c (τ a) := by
    simp only [f, Rows.ex]
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) cv.le
  have l1 := mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left S (by norm_num))) (show (0 : ℝ) ≤ L by exact_mod_cast L0)
  have l2 : (L : ℝ) * ((E : ℝ) / 2 ^ 16) ≤ ∑ x, ∑ u ∈ T.nbr x, ((D.U.getD (code T (hex τ a b c) x u) 0 : ℤ) : ℝ) * f x u := l1.trans len
  have fin : ((∑ v, m.getD (cls T (hex τ a b c) v) 0 : ℤ) : ℝ) + L * E ≤ 12 * lam := by
    have := tt
    change _ + ∑ x, ∑ u ∈ T.nbr x, ((D.U.getD (code T (hex τ a b c) x u) 0 : ℤ) : ℝ) * f x u ≤ _ at this
    linarith
  have fin' : ∑ v, m.getD (cls T (hex τ a b c) v) 0 + L * E ≤ 12 * lam := by exact_mod_cast fin
  rw [su] at fin'
  have := affine (A := 12 * lam + 1) (c := 6 * m.getD 0 0 + (N - 6) * m.getD 3 0 + 12 * (m.getD 1 0 - m.getD 3 0) + L * E) (s := m.getD 2 0 - 2 * m.getD 1 0 + m.getD 3 0)
    (a := 0) (b := 6) (k := (dbl T (hex τ a b c)).card) (Nat.zero_le _) le6 (by push_cast; linarith) (by push_cast; linarith)
  linarith

end Lines.Ess3
end
#print axioms Lines.Ess3.no_path3

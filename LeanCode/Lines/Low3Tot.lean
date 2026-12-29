import Lines.Low3Cfg

/-! # The stars of all vertices together -/

noncomputable section
namespace Lines.Low3
open Finset Tammes Tammes.Hull27 Tammes.CertK Lines.Forbid
open Tammes.Hull27.Atlas (mem_nbr)
open Blk (Bk Good)
open scoped RealInnerProductSpace Classical
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {L : List Bk} {D : Dat} {S : Sys}

theorem ifl_cast (b : Bool) (x : ℤ) : ((ifl b x : ℤ) : ℝ) = if b = true then (x : ℝ) else 0 := by cases b <;> simp [ifl]
theorem neg_not (b : Bool) (x : ℤ) : neg (!b) x = -neg b x := by cases b <;> simp [neg]

theorem dot_eq : ∀ (l : List ℤ) (m : List ℕ), dot l m = ∑ k ∈ range l.length, l.getD k 0 * (m.getD k 0 : ℕ)
  | [], m => by simp [dot]
  | a :: l, [] => by simp [dot]
  | a :: l, n :: m => by rw [dot, dot_eq l m, List.length_cons, sum_range_succ']; simp [add_comm]

/-- the entries of the table: nonnegative convexity, no transfer for kinds without a sign -/
theorem look_ok (h : sgnL S 0 D.ed = true) (e i j b : ℕ) : sgnE (S.un (knd e)) (look D e i j b) = true := by
  have d0 : ∀ u, sgnE u ⟨0, 0, 0, 0, 0⟩ = true := by decide
  have key : ∀ (E : List (List (List (List Ed)))) (a k : ℕ), sgnL S a E = true → k < E.length → ((E.getD k []).all fun r => r.all fun s => s.all (sgnE (S.un (a + k)))) = true := by
    intro E
    induction E with
    | nil => intro a k _ hk; simp at hk
    | cons l E ih =>
      intro a k h hk
      simp only [sgnL, Bool.and_eq_true] at h
      cases k with
      | zero => simpa using h.1
      | succ k => have := ih (a + 1) k h.2 (by simpa using hk); rw [List.getD_cons_succ, show a + (k + 1) = a + 1 + k by ring]; exact this
  unfold look
  by_cases h1 : knd e < D.ed.length
  swap
  · rw [List.getD_eq_default D.ed _ (not_lt.mp h1)]; simp [d0]
  have k := key D.ed 0 (knd e) h h1
  rw [zero_add] at k
  set A := D.ed.getD (knd e) []
  by_cases h2 : Nat.min i j < A.length
  swap
  · rw [List.getD_eq_default A _ (not_lt.mp h2)]; simp [d0]
  rw [List.getD_eq_getElem A _ h2]
  have k2 := List.all_eq_true.mp k _ (List.getElem_mem h2)
  set B := A[Nat.min i j]
  by_cases h3 : Nat.max i j < B.length
  swap
  · rw [List.getD_eq_default B _ (not_lt.mp h3)]; simp [d0]
  rw [List.getD_eq_getElem B _ h3]
  have k3 := List.all_eq_true.mp k2 _ (List.getElem_mem h3)
  set F := B[Nat.max i j]
  by_cases h4 : b < F.length
  swap
  · rw [List.getD_eq_default F _ (not_lt.mp h4)]; exact d0 _
  rw [List.getD_eq_getElem F _ h4]
  exact List.all_eq_true.mp k3 _ (List.getElem_mem h4)

/-- an affine function of a number between `a` and `b` is at least the smaller value at the ends -/
theorem affine {A c s : ℤ} {a b k : ℕ} (h1 : a ≤ k) (h2 : k ≤ b) (ha : A ≤ c + s * a) (hb : A ≤ c + s * b) : A ≤ c + s * k := by
  have h1 : (a : ℤ) ≤ k := by exact_mod_cast h1
  have h2 : (k : ℤ) ≤ b := by exact_mod_cast h2
  rcases le_total 0 s with h | h
  · nlinarith
  · nlinarith

theorem star_ge {lam : ℤ} {m : List ℤ} {a : Lb} (h : starOK S lam m a = true) {d k o : ℕ} (dl : a.dl ≤ d) (dh : d ≤ a.dh) (kl : a.kl ≤ k) (kh : k ≤ a.kh) (kd : k ≤ d) (ol : a.ol ≤ o) (oh : o ≤ a.oh)
    (od : o ≤ d) : m.getD a.c 0 * 1000000 ≤ star S lam a d k o := by
  have h := (List.all_eq_true.mp h) d (List.mem_range.mpr (by omega))
  rw [Bool.or_eq_true, Bool.not_eq_true'] at h
  replace h := h.resolve_left (by rw [Nat.ble_eq_true_of_le dl]; simp)
  simp only [ends, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := h
  have mn (x y : ℕ) : Nat.min x y = min x y := rfl
  simp only [mn] at p1 p2 p3 p4
  have e (k o : ℕ) : star S lam a d k o = (a.w * 411774877696 + (-(d * a.p) - 2 * dot a.ck (S.cnt a.c) - 2 * (k * a.g) + lam * (6 - d)) * 1000000) + (-a.h * 1000000) * o := by unfold star; ring
  have e' (k o : ℕ) : star S lam a d k o = (a.w * 411774877696 + (-(d * a.p) - 2 * dot a.ck (S.cnt a.c) - o * a.h + lam * (6 - d)) * 1000000) + (-2 * a.g * 1000000) * k := by unfold star; ring
  have o1 : min a.ol d ≤ o := (min_le_left _ _).trans ol
  have o2 : o ≤ min a.oh d := le_min oh od
  have q1 : m.getD a.c 0 * 1000000 ≤ star S lam a d (min a.kl d) o := by rw [e]; exact affine o1 o2 (by rw [← e]; exact p1) (by rw [← e]; exact p2)
  have q2 : m.getD a.c 0 * 1000000 ≤ star S lam a d (min a.kh d) o := by rw [e]; exact affine o1 o2 (by rw [← e]; exact p3) (by rw [← e]; exact p4)
  rw [e']; exact affine ((min_le_left _ _).trans kl) (le_min kh kd) (by rw [← e']; exact q1) (by rw [← e']; exact q2)

namespace Cfg
variable {cl : Fin N → ℕ} {e : Fin N → Fin N → ℕ} (C : Cfg S D T c0 Y cl e)
include C

/-- the kinds of the edges at a vertex -/
theorem kinds (v : Fin N) (a : Lb) (ha : a.c = cl v) (ck : ckOK S a = true) : ∑ u ∈ T.nbr v, cki a (e v u) = dot a.ck (S.cnt a.c) := by
  have z : ∀ k, a.ck.getD k 0 ≠ 0 → k < a.ck.length ∧ (S.cnt a.c).getD k 0 ≠ 0 := fun k hk => by
    have q : k < a.ck.length := by by_contra q; exact hk (List.getD_eq_default _ _ (not_lt.mp q))
    have := List.all_eq_true.mp ck k (List.mem_range.mpr q)
    rw [Bool.or_eq_true, decide_eq_true_iff, Bool.not_eq_true'] at this
    exact ⟨q, fun h => by rcases this with h' | h'; exacts [hk h', by rw [h] at h'; simp at h']⟩
  rw [dot_eq]
  have : ∀ u ∈ T.nbr v, cki a (e v u) = ∑ k ∈ range a.ck.length, if knd (e v u) = k then a.ck.getD k 0 else 0 := fun u _ => by
    rw [sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra q; exact h (mem_range.mpr (z _ q).1)
  rw [sum_congr rfl this, sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  by_cases h : a.ck.getD k 0 = 0
  · rw [h, zero_mul, zero_mul]
  · have c := C.cnt v k (ha ▸ (z k h).2)
    rw [c, ha]

variable (H : IsHull T c0 Y R g) (s : Sep c0 Y) (hc : c0 < 1)
include H s hc

set_option maxHeartbeats 1000000 in
/-- **The sum of the stars.** `m`: a bound for the star of every class; the charges `U x` of the codes stay. -/
theorem total {n : ℕ} {rs ds : List ℕ} (good : Good c0 n rs ds L) (fm : form S D = true) (sy : ∀ a b, S.cod a b = S.cod b a) (ok : ∀ i < D.lb.length, tiles L D S i = true) {lam : ℤ} {m : List ℤ}
    (st : D.lb.all (starOK S lam m) = true) :
    ((∑ v, m.getD (cl v) 0 : ℤ) : ℝ) / 2 ^ 16 + ∑ x, ∑ u ∈ T.nbr x, (D.U.getD (e x u) 0 : ℝ) * Rows.ex c0 Y x u ≤ 12 * lam / 2 ^ 16 := by
  have r := H.reg
  simp only [form, Bool.and_eq_true] at fm
  obtain ⟨sg, co, lbs⟩ := fm
  set l := lb D T c0 Y cl with hl
  set b := bi D c0 Y e with hb
  let a : Fin N → Lb := fun v => Low3.lab D (l v)
  have amem v : a v ∈ D.lb := by
    show D.lb.getD _ _ ∈ _
    rw [List.getD_eq_getElem _ _ (C.lab v)]; exact List.getElem_mem _
  have w0 v : (a v).w ≤ 0 := by
    have := List.all_eq_true.mp lbs _ (amem v); simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have ck v : ckOK S (a v) = true := by
    have := List.all_eq_true.mp lbs _ (amem v); simp only [Bool.and_eq_true] at this; exact this.2
  let E : Fin N → Fin N → Ed := fun x u => look D (e x u) (l x) (l u) (b x u)
  have Eok x u : (0 ≤ (E x u).c ∧ 0 ≤ (E x u).n ∧ 0 ≤ (E x u).q) ∧ (S.un (knd (e x u)) = true → (E x u).l = 0 ∧ (E x u).t = 0) := by
    have := look_ok sg (e x u) (l x) (l u) (b x u)
    unfold sgnE at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at this
    exact ⟨this.1, fun h => this.2.resolve_left (by rw [h]; simp)⟩
  have cutE {x u} (h : T.edge x u) : cuts D (e u x) = cuts D (e x u) := by unfold cuts; rw [C.rev x u h]
  have bE {x u} (h : T.edge x u) : b u x = b x u := by simp only [hb, bi, cutE h, ex_symm u x]
  have Er {x u} (h : T.edge x u) : E u x = E x u := by
    show look _ _ _ _ _ = look _ _ _ _ _
    rw [bE h, look_comm]; unfold look; rw [C.rev x u h]
  have sgr {x u} (h : T.edge x u) (f : Ed → ℤ) (hf : S.un (knd (e x u)) = true → f (E x u) = 0) : neg (odd (e u x)) (f (E u x)) = -neg (odd (e x u)) (f (E x u)) := by
    have := C.sgn x u h
    rw [Er h]
    cases k : S.un (knd (e x u)) with
    | true => rw [hf k]; cases odd (e u x) <;> cases odd (e x u) <;> rfl
    | false => rw [this k, neg_not]
  let X : Fin N → Fin N → ℝ := fun x u => xs c0 (R x u) (g x u)
  have Xe {x u} (h : T.edge x u) : X x u = Rows.ex c0 Y x u := ex_xs H h
  have Xr {x u} (h : T.edge x u) : X u x = X x u := by rw [Xe h, Xe (r.rev h), ex_symm]
  have X0 {x u} (h : T.edge x u) : 0 ≤ X x u := by rw [Xe h]; exact C.ex0 H s hc h
  let Uk : Fin N → Fin N → ℤ := fun x u => D.U.getD (e x u) 0
  let B : Fin N → Fin N → ℝ := fun x u => ((neg (odd (e x u)) (E x u).l + Uk x u : ℤ) : ℝ) * X x u
  let n' : Fin N → Fin N → ℝ := fun x u => mom ((E x u).c, (E x u).n, (E x u).q) (X x u) / 2
  have basic := H.toMetric.basic' r (fun v => ((a v).w : ℝ)) n' B
    (fun x u h => div_nonneg (mom_nonneg (a := ((E x u).c, (E x u).n, (E x u).q)) (Eok x u).1 (X0 h)) (by norm_num)) (fun x u h => by simp only [n', Er h, Xr h])
  -- the prices of the corners
  let lg : Fin N → Fin N → Bool := fun x u => lng D (e x u) (b x u)
  have lgr {x u} (h : T.edge x u) : lg u x = lg x u := by
    show lng _ _ _ = lng _ _ _
    unfold lng lo; rw [cutE h, bE h]
  have lgi {x u} (h : T.edge x u) : lg x u = decide (Long D c0 Y x u) := C.lng_iff H s hc co h
  let py : Fin N → Fin N → ℤ := fun x u => pay (a x) (a u) (e x u) (lg x u) (E x u)
  let P : Fin N → Fin N → ℤ := fun x u => (a x).p + py x u + ifl (lg u (T.turn x u)) (a x).h
  have key := r.sum_tiles (fun x u => (((a x).w : ℝ) + (a u).w + 2 * n' x u) * om (R x u) (g x u) + B x u) (fun x u => (P x u : ℝ) / 2 ^ 16) fun x u y t => by
    have tb := tb_all good co sy ok (C.adm H s hc co t)
    have r1 := H.R_tri t
    have r2 := (H.R_tri t.rot).trans r1
    have i1 := C.inF H s hc co t.uy
    have i2 := C.inF H s hc co t.yx
    rw [r1] at i1
    rw [r2] at i2
    have q := tb _ _ _ _ (H.toMetric.tile r s t) (C.inF H s hc co t.xu) i1 i2
    have hP : P x u + P u y + P y x = (a x).p + (a u).p + (a y).p + (py x u + py u y + py y x) + (ifl (lg u y) (a x).h + ifl (lg y x) (a u).h + ifl (lg x u) (a y).h) := by
      simp only [P, t.a.next, t.b.next, t.c.next]; ring
    change sf c0 (Forbid.mk _ _ _) _ _ + sf c0 (Forbid.mk _ _ _) _ _ + sf c0 (Forbid.mk _ _ _) _ _ ≤ (((a x).p + (a u).p + (a y).p + (py x u + py u y + py y x) + (ifl (lg u y) (a x).h + ifl (lg y x) (a u).h + ifl (lg x u) (a y).h) : ℤ) : ℝ) / 2 ^ 16 at q
    rw [sf_mk, sf_mk, sf_mk, ← hP] at q
    unfold phi at q
    simp only [n', B, X, r1, r2, Uk]
    push_cast at q ⊢
    change _ ≤ _ at q
    linarith
  -- the sums of the prices
  let half : Fin N → Fin N → ℤ := fun x u => cki (a x) (e x u) + ifl (lg x u) (a x).g
  let tr : Fin N → Fin N → ℤ := fun x u => neg (odd (e x u)) (E x u).t
  have tr0 : ∑ x, ∑ u ∈ T.nbr x, tr x u = 0 := by
    have := sum_dart_anti r (fun x u => (tr x u : ℝ)) fun x u h => by
      have := sgr h Ed.t fun k => ((Eok x u).2 k).2
      show ((neg (odd (e u x)) (E u x).t : ℤ) : ℝ) = -((neg (odd (e x u)) (E x u).t : ℤ) : ℝ)
      rw [this]; push_cast; rfl
    exact_mod_cast this
  have pyh {x u} (h : T.edge x u) : py x u = half x u + half u x + tr x u := by
    have k : cki (a u) (e u x) = cki (a u) (e x u) := by unfold cki; rw [C.rev x u h]
    have il (b : Bool) (p q : ℤ) : ifl b (p + q) = ifl b p + ifl b q := by cases b <;> simp [ifl]
    simp only [py, half, tr, pay, k, lgr h, il]; ring
  have hs v : ∑ u ∈ T.nbr v, half v u = dot (a v).ck (S.cnt (a v).c) + kc D T c0 Y v * (a v).g := by
    simp only [half]
    rw [sum_add_distrib, C.kinds v (a v) (C.fit' v).1 (ck v)]
    congr 1
    have : ∀ u ∈ T.nbr v, ifl (lg v u) (a v).g = if Long D c0 Y v u then (a v).g else 0 := fun u hu => by
      rw [lgi (mem_nbr.mp hu)]; by_cases h : Long D c0 Y v u <;> simp [ifl, h]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have os v : ∑ u ∈ T.nbr v, ifl (lg u (T.turn v u)) (a v).h = oc D T c0 Y v * (a v).h := by
    have : ∀ u ∈ T.nbr v, ifl (lg u (T.turn v u)) (a v).h = if Long D c0 Y u (T.turn v u) then (a v).h else 0 := fun u hu => by
      rw [lgi (r.corner (mem_nbr.mp hu)).uy]; by_cases h : Long D c0 Y u (T.turn v u) <;> simp [ifl, h]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have Ps : ∑ x, ∑ u ∈ T.nbr x, P x u = ∑ v, ((T.nbr v).card * (a v).p + 2 * dot (a v).ck (S.cnt (a v).c) + 2 * (kc D T c0 Y v * (a v).g) + oc D T c0 Y v * (a v).h) := by
    have e1 : ∑ x, ∑ u ∈ T.nbr x, py x u = 2 * ∑ x, ∑ u ∈ T.nbr x, half x u := by
      have e0 : ∑ x, ∑ u ∈ T.nbr x, py x u = ∑ x, ∑ u ∈ T.nbr x, (half x u + half u x + tr x u) := sum_congr rfl fun x _ => sum_congr rfl fun u hu => pyh (x := x) (u := u) (mem_nbr.mp hu)
      rw [e0]
      simp only [sum_add_distrib]
      rw [tr0, r.sum_dart_rev half]; ring
    simp only [P, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [e1]
    simp only [hs, os, sum_add_distrib, mul_sum, mul_add]
    ring
  have Bs : ∑ x, ∑ u ∈ T.nbr x, B x u = ∑ x, ∑ u ∈ T.nbr x, (D.U.getD (e x u) 0 : ℝ) * Rows.ex c0 Y x u := by
    have z := sum_dart_anti r (fun x u => ((neg (odd (e x u)) (E x u).l : ℤ) : ℝ) * X x u) fun x u h => by
      have := sgr h Ed.l fun k => ((Eok x u).2 k).1
      show ((neg (odd (e u x)) (E u x).l : ℤ) : ℝ) * X u x = -(((neg (odd (e x u)) (E x u).l : ℤ) : ℝ) * X x u)
      rw [this, Xr h]; push_cast; ring
    have : ∀ x, ∀ u ∈ T.nbr x, B x u = ((neg (odd (e x u)) (E x u).l : ℤ) : ℝ) * X x u + (D.U.getD (e x u) 0 : ℝ) * Rows.ex c0 Y x u := fun x u hu => by
      simp only [B, Uk, ← Xe (mem_nbr.mp hu)]; push_cast; ring
    rw [sum_congr rfl fun x _ => sum_congr rfl (this x)]
    simp only [sum_add_distrib]
    rw [z, zero_add]
  -- the stars
  let Q : Fin N → ℤ := fun v => -((T.nbr v).card * (a v).p) - 2 * dot (a v).ck (S.cnt (a v).c) - 2 * (kc D T c0 Y v * (a v).g) - oc D T c0 Y v * (a v).h + lam * (6 - (T.nbr v).card)
  have sv v : (m.getD (cl v) 0 : ℝ) / 2 ^ 16 ≤ 2 * Real.pi * (a v).w + (Q v : ℝ) / 2 ^ 16 := by
    obtain ⟨c, d, k, o⟩ := C.fit' v
    have := star_ge (S := S) (List.all_eq_true.mp st _ (amem v)) d.1 d.2 k.1 k.2 (card_filter_le _ _) o.1 o.2 (card_filter_le _ _)
    rw [show (a v).c = cl v from c] at this
    refine RingData.star_le (w0 v) ?_
    rw [show (10 : ℤ) ^ 6 = 1000000 by norm_num]
    refine this.trans (le_of_eq ?_)
    show star S lam (a v) (T.nbr v).card (kc D T c0 Y v) (oc D T c0 Y v) = (a v).w * 411774877696 + (-((T.nbr v).card * (a v).p) - 2 * dot (a v).ck (S.cnt (a v).c) - 2 * (kc D T c0 Y v * (a v).g) - oc D T c0 Y v * (a v).h + lam * (6 - (T.nbr v).card)) * 1000000
    unfold star; ring
  have sm := sum_le_sum fun v (_ : v ∈ univ) => sv v
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← sum_div] at sm
  have deg := H.degsum
  have degz : ∑ v, ((T.nbr v).card : ℤ) = 6 * N - 12 := by
    have : ((∑ v, (T.nbr v).card : ℕ) : ℤ) + 12 = 6 * N := by exact_mod_cast deg
    push_cast at this; linarith
  have Qs : ∑ v, Q v = -∑ x, ∑ u ∈ T.nbr x, P x u + 12 * lam := by
    rw [Ps]
    have : ∀ v, Q v = -((T.nbr v).card * (a v).p + 2 * dot (a v).ck (S.cnt (a v).c) + 2 * (kc D T c0 Y v * (a v).g) + oc D T c0 Y v * (a v).h) + (lam * 6 - lam * (T.nbr v).card) := fun v => by simp only [Q]; ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, sum_neg_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, degz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have Qr : ∑ v, (Q v : ℝ) = -∑ x, ∑ u ∈ T.nbr x, (P x u : ℝ) + 12 * lam := by exact_mod_cast Qs
  have key2 : ∑ x, ∑ u ∈ T.nbr x, (P x u : ℝ) / 2 ^ 16 = (∑ x, ∑ u ∈ T.nbr x, (P x u : ℝ)) / 2 ^ 16 := by simp only [← sum_div]
  rw [key2] at key
  rw [Bs] at basic
  rw [Qr] at sm
  have bas : 2 * Real.pi * ∑ v, ((a v).w : ℝ) + ∑ x, ∑ u ∈ T.nbr x, (D.U.getD (e x u) 0 : ℝ) * Rows.ex c0 Y x u ≤ (∑ x, ∑ u ∈ T.nbr x, (P x u : ℝ)) / 2 ^ 16 := basic.trans key
  push_cast
  rw [neg_add_eq_sub, sub_div] at sm
  linarith
end Cfg
end Lines.Low3
end

import Lines.Cert18Cap
import Lines.Cert18FastK
import Lines.RegionMk

/-! # The static checks of many cells of one triangulation

`goes_ownF`: the theorem `goes_ownC` of `Lines/Cert18Cap.lean` with the checks of `Lines/Cert18FastK.lean`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

theorem anti_co {n : ℕ} {T : List (List Int)} (h : dirOk n T = true) {i : ℕ} (hi : i < n) : co T (i + n) 0 = -co T i 0 ∧ co T (i + n) 1 = -co T i 1 ∧ co T (i + n) 2 = -co T i 2 := by
  have k := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  exact k.2

theorem co_mate {n : ℕ} {T : List (List Int)} (h : dirOk n T = true) {i : ℕ} (hi : i < n + n) : co T (mate n i) 0 = -co T i 0 ∧ co T (mate n i) 1 = -co T i 1 ∧ co T (mate n i) 2 = -co T i 2 := by
  rw [mate_eq]
  split_ifs with q
  · exact anti_co h q
  · have k := anti_co h (i := i - n) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at k
    obtain ⟨a, b, c⟩ := k
    exact ⟨by rw [a, neg_neg], by rw [b, neg_neg], by rw [c, neg_neg]⟩

theorem gr_mate {n : ℕ} {T : List (List Int)} (h : dirOk n T = true) {i j : ℕ} (hi : i < n + n) (hj : j < n + n) : gr T (mate n i) (mate n j) = gr T i j := by
  obtain ⟨a, b, c⟩ := co_mate h hi
  obtain ⟨a', b', c'⟩ := co_mate h hj
  unfold gr
  rw [a, b, c, a', b', c']; ring

theorem gr_has {T : List (List Int)} {i j : ℕ} {r : ℕ × ℕ} (h : has i j [r] = true) : gr T i j = gr T r.1 r.2 := by
  rcases has_iff.mp h with h | h
  · rw [List.mem_singleton] at h; rw [← h]
  · rw [List.mem_singleton] at h; rw [← h]; exact gr_comm _ _ _

theorem gr_place {n : ℕ} {T : List (List Int)} (h : dirOk n T = true) {R : List (ℕ × ℕ)} {i j x : ℕ} (hi : i < n + n) (hj : j < n + n) (p : placeOk n R i j x = true) :
    x < R.length ∧ gr T i j = gr T (R.getD x (0, 0)).1 (R.getD x (0, 0)).2 := by
  simp only [placeOk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq] at p
  refine ⟨p.1, ?_⟩
  rcases p.2 with q | q
  · exact gr_has q
  · rw [← gr_mate h hi hj]; exact gr_has q

theorem numQ_get {T : List (List Int)} {p q : ℕ} {ch cd : ℤ} : ∀ {R : List (ℕ × ℕ)} {X Ds : List Iv}, numQ T p q ch cd R X Ds = true → ∀ x < R.length,
    nearOk T (R.getD x (0, 0)).1 (R.getD x (0, 0)).2 (X.getD x z0) = true ∧ loC p q (Ds.getD x z0).lo = true ∧
      (hiC p q (Ds.getD x z0).hi || startCap ch cd (gr T (R.getD x (0, 0)).1 (R.getD x (0, 0)).2) (Ds.getD x z0)) = true
  | [], _, _, _ => fun x hx => absurd hx (Nat.not_lt_zero x)
  | r :: R, x :: X, d :: Ds, h => by
    simp only [numQ, Bool.and_eq_true] at h
    obtain ⟨⟨⟨a, b⟩, c⟩, l⟩ := h
    intro i hi
    cases i with
    | zero => exact ⟨a, b, c⟩
    | succ i => exact numQ_get l i (by simpa using hi)
  | _ :: _, [], _, h => by simp [numQ] at h
  | _ :: _, _ :: _, [], h => by simp [numQ] at h

theorem same_eq {a b : Iv} (h : same a b = true) : a = b := by
  simp only [same, Bool.and_eq_true, le_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  cases a; cases b; simp only at h1 h2 h3 h4
  rw [le_antisymm h1 h2, le_antisymm h3 h4]

theorem side_fast {n : ℕ} {D : Inst} (dir : dirOk n D.T = true) (hC : D.C = []) (hG : D.Dg = []) {R : List (ℕ × ℕ)} {X Ds : List Iv} {ch cd : ℤ} (num : numQ D.T D.p D.q ch cd R X Ds = true)
    {i j x : ℕ} (s : sideS n D.E R i j x = true) {k : Bool} (hk : (!k) = true) : sideC D ch cd i j (X.getD x z0) (Ds.getD x z0) k = true := by
  simp only [sideS, Bool.and_eq_true, Nat.blt_eq] at s
  obtain ⟨⟨⟨⟨e, ne⟩, p⟩, hi⟩, hj⟩ := s
  obtain ⟨hx, g⟩ := gr_place dir hi hj p
  obtain ⟨a, b, c⟩ := numQ_get num x hx
  have k0 : k = false := by simpa using hk
  have a' : nearOk D.T i j (X.getD x z0) = true := by unfold nearOk at a ⊢; rw [g]; exact a
  rw [← g] at c
  unfold sideC
  rw [hC, hG, e, a', b, ne, k0]
  simpa [has] using c

theorem lt_mn {a b : ℤ} : lt 0 (mn a b) = true ↔ lt 0 a = true ∧ lt 0 b = true := by
  simp only [lt_iff]; unfold mn; split
  · next h => rw [le_iff] at h; exact ⟨fun k => ⟨k, by omega⟩, fun k => k.1⟩
  · next h => rw [← Bool.not_eq_true, le_iff] at h; exact ⟨fun k => ⟨by omega, k⟩, fun k => k.2⟩
theorem dval_swap (x y z : ℤ) : dval x z y = dval x y z := by unfold dval; ring
theorem cornerOk_mate {n : ℕ} {k : Cor} (h : cornerOk k = true) : cornerOk (mateC n k) = true := by
  simp only [cornerOk, mateC, dlo, Bool.and_eq_true, lt_mn] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  refine ⟨⟨⟨⟨⟨⟨a, c⟩, b⟩, d⟩, f⟩, e⟩, ?_⟩
  simp only [dval_swap (Loc.K.full k.x k.dx).lo, dval_swap (Loc.K.full k.x k.dx).hi]
  tauto
theorem clsB_mate {n : ℕ} {b : Bool} {k : Cor} (h : clsB b k = true) : clsB b (mateC n k) = true := by
  cases b with
  | true => simp only [clsB, acuteOk, mateC] at h ⊢; rw [mul_comm]; exact h
  | false =>
    simp only [clsB, wideOk, wide, mateC] at h ⊢
    rw [mul_comm (far (Loc.K.full k.z k.dz)), mul_comm (sc * sc - far (Loc.K.full k.z k.dz) * far (Loc.K.full k.z k.dz))]; exact h
theorem cls_flag {A : List N3} {k : Cor} {b : Bool} (e : (A.elem (lb k) == b) = true) (h : clsB b k = true) : clsOk A [] k = true := by
  rw [beq_iff_eq] at e
  have e' : A.elem (k.a, k.b, k.c) = b := e
  unfold clsOk
  rw [e']
  cases b with
  | true => exact h
  | false => show (wideOk k || _) = true; rw [show wideOk k = true from h]; rfl

theorem corner_fast {n : ℕ} {D : Inst} (dir : dirOk n D.T = true) (hC : D.C = []) (hG : D.Dg = []) (hL : D.loose = []) {R : List (ℕ × ℕ)} {X Ds : List Iv} {ch cd : ℤ} (num : numQ D.T D.p D.q ch cd R X Ds = true)
    {A : List N3} {t : Tm} {f : Bool} (q : cornerQ X Ds t f = true) (f1 : (A.elem (lb t.k) == f) = true) (f2 : (A.elem (mlb n (lb t.k)) == f) = true)
    (s : cornerS n D.E R (lb t.k) (t.ix, t.iy, t.iz) = true) (s' : cornerS n D.E R (mlb n (lb t.k)) (t.ix, t.iz, t.iy) = true) :
    corC D ch cd A t.k = true ∧ corC D ch cd A (mateC n t.k) = true := by
  simp only [cornerQ, Bool.and_eq_true] at q
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨x1, y1⟩, z1⟩, x2⟩, y2⟩, z2⟩, k1⟩, k2⟩, k3⟩, c1⟩, l⟩ := q
  have c2 := cornerOk_mate (n := n) c1
  have l1 : clsOk A D.loose t.k = true := by rw [hL]; exact cls_flag f1 l
  have l2 : clsOk A D.loose (mateC n t.k) = true := by rw [hL]; exact cls_flag f2 (clsB_mate l)
  simp only [cornerS, Bool.and_eq_true, lb, mlb] at s s'
  obtain ⟨⟨a, b⟩, c⟩ := s
  obtain ⟨⟨a', b'⟩, c'⟩ := s'
  have sa := side_fast dir hC hG num a k1
  have sb := side_fast dir hC hG num b k2
  have sc := side_fast dir hC hG num c k3
  have sa' := side_fast dir hC hG num a' k1
  have sb' := side_fast dir hC hG num b' k3
  have sc' := side_fast dir hC hG num c' k2
  rw [← same_eq x1, ← same_eq x2] at sa sa'
  rw [← same_eq y1, ← same_eq y2] at sb sc'
  rw [← same_eq z1, ← same_eq z2] at sc sb'
  constructor
  · unfold corC; rw [sa, sb, sc, c1, l1]; rfl
  · unfold corC
    show (sideC D ch cd (mate n t.k.c) (mate n t.k.b) t.k.x t.k.dx t.k.kx && sideC D ch cd (mate n t.k.a) (mate n t.k.c) t.k.z t.k.dz t.k.kz
      && sideC D ch cd (mate n t.k.a) (mate n t.k.b) t.k.y t.k.dy t.k.ky && cornerOk (mateC n t.k) && clsOk A D.loose (mateC n t.k)) = true
    rw [sa', sb', sc', c2, l2]; rfl

theorem corners_get {n : ℕ} {A : List N3} {X Ds : List Iv} : ∀ {es : List (Tm × Tm)} {fl : List (Bool × Bool)}, cornersQ X Ds es fl = true → flagsQ n A (shp es) fl = true → ∀ t ∈ es, ∃ b : Bool × Bool,
    (cornerQ X Ds t.1 b.1 = true ∧ (A.elem (lb t.1.k) == b.1) = true ∧ (A.elem (mlb n (lb t.1.k)) == b.1) = true) ∧
      (cornerQ X Ds t.2 b.2 = true ∧ (A.elem (lb t.2.k) == b.2) = true ∧ (A.elem (mlb n (lb t.2.k)) == b.2) = true)
  | [], _, _, _ => fun t h => absurd h List.not_mem_nil
  | e :: es, [], h, _ => by simp [cornersQ] at h
  | e :: es, b :: fl, h, g => by
    have g' : flagsQ n A ((shpT e.1, shpT e.2) :: shp es) (b :: fl) = true := g
    simp only [cornersQ, flagsQ, Bool.and_eq_true] at h g'
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := g'
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨b, ⟨h1, g1, g2⟩, ⟨h2, g3, g4⟩⟩
    · exact corners_get h3 g5 t ht

theorem edgesT_mem : ∀ {es : List (Tm × Tm)} (k : ℕ) {e : Edge}, e ∈ edgesT k es → ∃ t ∈ es, e.c1 = t.1.k ∧ e.c2 = t.2.k
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, k, e, h => by
    unfold edgesT at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨t, m, r⟩ := edgesT_mem k h; exact ⟨t, List.mem_cons_of_mem _ m, r⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, List.mem_cons_self, rfl, rfl⟩
      · obtain ⟨t, m, r⟩ := edgesT_mem (k + 1) h; exact ⟨t, List.mem_cons_of_mem _ m, r⟩

theorem own_edgesT : ∀ (es : List (Tm × Tm)) (k : ℕ), ownOk k (edgesT k es) = true
  | [], _ => rfl
  | a :: l, k => by
    unfold edgesT
    cases h : a.1.k.kx with
    | true => simp only [ownOk, h, Bool.and_eq_true, Nat.beq_eq]; exact ⟨trivial, own_edgesT l k⟩
    | false => simp only [ownOk, h, Bool.and_eq_true, Nat.beq_eq]; exact ⟨trivial, own_edgesT l (k + 1)⟩

theorem reps_shp (es : List (Tm × Tm)) : reps es = repsS (shp es) := by unfold reps repsS shp; rw [List.map_map]; rfl

/-- the corners -/
theorem ok2C_fast {n : ℕ} {D : Inst} (eN : D.N = n + n) (dir : dirOk n D.T = true) (hC : D.C = []) (hG : D.Dg = []) (hr : D.rows = []) (hL : D.loose = []) (n1 : 0 < D.n) (q0 : 0 < D.q) {es : List (Tm × Tm)} (hes : D.corners = edgesT 0 es)
    {s : List ((N3 × N3) × (N3 × N3))} (hs : shp es = s) (sq : shapeQ n D.E s = true) {ch cd : ℤ} {A : List N3} {fl : List (Bool × Bool)} (fg : flagsQ n A s fl = true) {X Ds : List Iv} (fq : fastQ D.T D.p D.q ch cd es fl X Ds = true) : ok2C n ch cd D A = true := by
  simp only [fastQ, Bool.and_eq_true] at fq
  obtain ⟨num, cq⟩ := fq
  rw [reps_shp, hs] at num
  unfold shapeQ at sq
  rw [all_iff] at sq
  have key : ∀ t ∈ es, (corC (full n D) ch cd A t.1.k = true ∧ corC (full n D) ch cd A (mateC n t.1.k) = true) ∧ (corC (full n D) ch cd A t.2.k = true ∧ corC (full n D) ch cd A (mateC n t.2.k) = true)
      ∧ t.2.k.b = t.1.k.c ∧ t.2.k.c = t.1.k.b ∧ t.1.k.kx = false ∧ t.2.k.kx = false := fun t ht => by
    obtain ⟨bb, ⟨a1, a1', a1''⟩, ⟨a2, a2', a2''⟩⟩ := corners_get (n := n) (A := A) cq (by rw [hs]; exact fg) t ht
    have b := sq (shpT t.1, shpT t.2) (by rw [← hs]; exact List.mem_map.mpr ⟨t, ht, rfl⟩)
    simp only [Bool.and_eq_true, Nat.beq_eq] at b
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := b
    refine ⟨corner_fast (D := full n D) dir hC hG hL num a1 a1' a1'' b1 b2, corner_fast (D := full n D) dir hC hG hL num a2 a2' a2'' b3 b4, b5, b6, ?_, ?_⟩
    · simp only [cornerQ, Bool.and_eq_true] at a1; simpa using a1.1.1.1.1.2
    · simp only [cornerQ, Bool.and_eq_true] at a2; simpa using a2.1.1.1.1.2
  simp only [ok2C, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  refine ⟨⟨⟨⟨⟨eN, by rw [hr]; rfl⟩, by rw [hes]; exact own_edgesT es 0⟩, n1⟩, q0⟩, ?_⟩
  rw [all_iff]
  intro e he
  have he' : e ∈ D.corners ++ D.corners.map (mateE n) := he
  rw [hes] at he'
  rcases List.mem_append.mp he' with h | h
  · obtain ⟨t, ht, h1, h2⟩ := edgesT_mem 0 h
    obtain ⟨⟨k1, _⟩, ⟨k2, _⟩, b1, b2, x1, x2⟩ := key t ht
    simp only [Bool.and_eq_true]
    refine ⟨⟨h1 ▸ k1, h2 ▸ k2⟩, ?_⟩
    simp only [twin, h1, h2, b1, b2, x1, x2, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, and_self]
  · obtain ⟨e', h', rfl⟩ := List.mem_map.mp h
    obtain ⟨t, ht, h1, h2⟩ := edgesT_mem 0 h'
    obtain ⟨⟨_, k1⟩, ⟨_, k2⟩, b1, b2, x1, x2⟩ := key t ht
    simp only [Bool.and_eq_true, mateE]
    refine ⟨⟨h1 ▸ k1, h2 ▸ k2⟩, ?_⟩
    simp only [twin, mateC, h1, h2, b1, b2, x1, x2, Bool.and_eq_true, Nat.beq_eq, beq_iff_eq, and_self]

theorem trs_edgesT : ∀ (es : List (Tm × Tm)) (k : ℕ), (edgesT k es).flatMap Inst.trs = (shp es).flatMap fun s => [s.1.1, s.2.1]
  | [], _ => rfl
  | a :: l, k => by
    unfold edgesT shp
    split <;> rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, trs_edgesT l] <;> rfl
theorem trs_mate (n : ℕ) : ∀ (es : List (Tm × Tm)) (k : ℕ), ((edgesT k es).map (mateE n)).flatMap Inst.trs = (shp es).flatMap fun s => [mlb n s.1.1, mlb n s.2.1]
  | [], _ => rfl
  | a :: l, k => by
    unfold edgesT shp
    split <;> rw [List.map_cons, List.flatMap_cons, List.map_cons, List.flatMap_cons, trs_mate n l] <;> rfl

/-- combinatorics and orientation: only the orientation is new for a cell -/
theorem ok3_fast {n : ℕ} {D D0 : Inst} {A : List N3} (h : ok3 n D0 A = true) {es es0 : List (Tm × Tm)} (hes : D.corners = edgesT 0 es) (hes0 : D0.corners = edgesT 0 es0) (hs : shp es = shp es0)
    (eN : D.N = D0.N) (eM : D.M = D0.M) (eC : D.chains = D0.chains) (ef : D.f0 = D0.f0) (eo : D.order = D0.order) (el : D.loose = D0.loose) (pos : posQ D.T D.M = true) : ok3 n D A = true := by
  have tr : (full n D).corners.flatMap Inst.trs = (full n D0).corners.flatMap Inst.trs := by
    show (D.corners ++ D.corners.map (mateE n)).flatMap Inst.trs = (D0.corners ++ D0.corners.map (mateE n)).flatMap Inst.trs
    rw [List.flatMap_append, List.flatMap_append, hes, hes0, trs_edgesT, trs_edgesT, trs_mate, trs_mate, hs]
  simp only [ok3, Inst.ok37, Bool.and_eq_true] at h ⊢
  rw [tr]
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, h5⟩, h6⟩ := h
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, pos⟩, ?_⟩, ?_⟩
  · show _ = true; rw [show (full n D).M = (full n D0).M from eM]; exact h1
  · rw [show (full n D).M = (full n D0).M from eM, show (full n D).chains = (full n D0).chains from eC]; exact h2
  · rw [show (full n D).loose = (full n D0).loose from el, show (full n D).chains = (full n D0).chains from eC]; exact h3
  · rw [show (full n D).M = (full n D0).M from eM, show (full n D).f0 = (full n D0).f0 from ef]; exact h5
  · rw [show (full n D).M = (full n D0).M from eM, show (full n D).f0 = (full n D0).f0 from ef, show (full n D).order = (full n D0).order from eo, show (full n D).N = (full n D0).N from eN]; exact h6

theorem places_fast {n : ℕ} {es es0 : List (Tm × Tm)} (hs : shp es = shp es0) {E : List (ℕ × ℕ)} (h : placesOk n es0 E = true) : placesOk n es E = true := by
  have key : ∀ l : List (Tm × Tm), placesOk n l E = (all (fun s => tmOk n (repsS (shp l)) ⟨⟨s.1.1.1, s.1.1.2.1, s.1.1.2.2, z0, z0, z0, z0, z0, z0, true, true, true⟩, s.1.2.1, s.1.2.2.1, s.1.2.2.2⟩
      && tmOk n (repsS (shp l)) ⟨⟨s.2.1.1, s.2.1.2.1, s.2.1.2.2, z0, z0, z0, z0, z0, z0, true, true, true⟩, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩) (shp l)
      && decide ((shp l).map (fun s => s.1.2.1) = List.range (repsS (shp l)).length) && all (fun e => (List.range (repsS (shp l)).length).any fun x => placeOk n (repsS (shp l)) e.1 e.2 x) E) := fun l => by
    have am : ∀ (p : ((N3 × N3) × (N3 × N3)) → Bool) (l : List (Tm × Tm)), all p (shp l) = all (fun e => p (shpT e.1, shpT e.2)) l := fun p l => by
      induction l with
      | nil => rfl
      | cons a l ih => show (p _ && all p (shp l)) = _; rw [ih]; rfl
    unfold placesOk
    rw [am, ← reps_shp]
    have m : (shp l).map (fun s => s.1.2.1) = l.map fun e => e.1.ix := by unfold shp; rw [List.map_map]; rfl
    rw [m]; rfl
  rw [key] at h ⊢
  rw [hs]; exact h

/-- the labels of a region -/
theorem mkReg_labels {N : ℕ} {E : List (Fin N × Fin N)} {b : List (ℤ × Option ℕ)} (h : E.length = b.length + b.length) : ((mkReg E b).map fun r => (r.a, r.b)) = E := by
  unfold mkReg
  rw [List.map_map]
  have : ((fun r : Rg N => (r.a, r.b)) ∘ fun x : (Fin N × Fin N) × (ℤ × Option ℕ) => (⟨x.1.1, x.1.2, x.2.1, x.2.2.isSome, x.2.2.getD 0⟩ : Rg N)) = Prod.fst := rfl
  rw [this]
  exact List.map_fst_zip (by rw [List.length_append]; exact h.le)

/-- **A cell with its own reference**; `D0`, `es0`: the triangulation, checked once. -/
theorem goes_ownF {n N : ℕ} {h : N = n + n} {D D0 : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} (cl : (lo : ℝ) / 10 ^ 15 ≤ c) (ch : c ≤ (hi : ℝ) / 10 ^ 15) {X : Fin n → V} {m : ℕ} {es es0 : List (Tm × Tm)}
    (o3 : ok3 n D0 A = true) (sq : shapeQ n D.E (shp es0) = true) {fl : List (Bool × Bool)} (fg : flagsQ n A (shp es0) fl = true) (pl : placesOk n es0 D.E = true) (hes0 : D0.corners = edgesT 0 es0)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    (eq : D.N = D0.N ∧ D.M = D0.M ∧ D.chains = D0.chains ∧ D.f0 = D0.f0 ∧ D.order = D0.order ∧ D.loose = D0.loose) (con : D.C = [] ∧ D.Dg = [] ∧ D.rows = [] ∧ D.loose = []) (n1 : 0 < D.n ∧ 0 < D.q) (eN : D.N = n + n)
    (hes : D.corners = edgesT 0 es) (dir : dirOk n D.T = true) (hs : shp es = shp es0) {Xs Ds : List Iv} (fq : fastQ D.T D.p D.q hi (10 ^ 15) es fl Xs Ds = true) (pos : posQ D.T D.M = true)
    {b : List (ℤ × Option ℕ)} (hb : E.length = b.length + b.length) {q : ℕ} (qp : 0 < q) (inn : rgInA D q hi (10 ^ 15) (mkReg E b) = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) (mkReg E b) (reps es) s = true)
    {Bs : List (List (Rg N))} (tr : TreeL n m es (leafO n D.T es q Bs) s) (ov : overOk D.T hi E = true) (go : ∀ B' ∈ Bs, Goes h c X q M B') : Goes h c X q M (mkReg E b) :=
  goes_ownC cl ch dir con.1 hes (ok2C_fast eN dir con.1 con.2.1 con.2.2.1 con.2.2.2 n1.1 n1.2 hes hs sq fg fq) (ok3_fast o3 hes hes0 hs eq.1 eq.2.1 eq.2.2.1 eq.2.2.2.1 eq.2.2.2.2.1 eq.2.2.2.2.2 pos) (places_fast hs pl) qp inn st tr hE
    (mkReg_labels hb) ov hM go

end Lines.LocK
#print axioms Lines.LocK.goes_ownF

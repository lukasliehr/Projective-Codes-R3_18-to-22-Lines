import Lines.SatCount
import Lines.Fam18R

/-! # Counting the stars of a degree: the result for a family

`noMap`: a triangulation of the class `q` that has none of the stars `Ws` does not exist, if `listOK` is true. `cover`: every triangulation of a family has one of the stars `Ws`; this is the hypothesis `cov` of
`DvR.searchCov` (Lines/FamCov.lean). Nothing is assumed about the number of lines, the degree `r`, the classes. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Count
open Tammes Hull27 Hull27.Atlas Lines.Gen Lines.Price
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c dg q r : ℕ} {D : Du} {X : ℕ → Bool} {S : ℕ} {J : List (ℕ × ℕ)} {E : Fee}

/-! ### The test, in real numbers -/
theorem edge_real {a b : ℕ} (h : edgeOK D r a b = true) : 2 * ((look D.B D.si (k2 a b) : ℝ) - D.B) + ((if a = r then (look D.B D.sp b : ℝ) - D.B else 0) + (if b = r then (look D.B D.sp a : ℝ) - D.B else 0)) ≤
    (look 0 D.sm (k2 a b) : ℝ) + (((look D.B D.de a : ℝ) - D.B) + ((look D.B D.de b : ℝ) - D.B)) := by
  have h := Nat.ble_eq.mp h
  simp only [iff_eq] at h
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  split_ifs at h ⊢ <;> linarith
theorem face_real {cap a b c : ℕ} (h : faceOK D cap r a b c = true) : (if a = r then (look D.B D.co (k2 c b) : ℝ) - D.B else 0) + ((if b = r then (look D.B D.co (k2 a c) : ℝ) - D.B else 0) + (if c = r then (look D.B D.co (k2 b a) : ℝ) - D.B else 0)) +
    (cap : ℝ) * ((look 0 D.ca (k3 a b c) : ℝ) + ((look 0 D.ca (k3 b c a) : ℝ) + (look 0 D.ca (k3 c a b) : ℝ))) ≤ ((look D.B D.si (k2 a b) : ℝ) - D.B) + (((look D.B D.si (k2 b c) : ℝ) - D.B) + ((look D.B D.si (k2 c a) : ℝ) - D.B)) := by
  have h := Nat.ble_eq.mp h
  simp only [iff_eq] at h
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  split_ifs at h ⊢ <;> linarith
theorem len_real {a b c : ℕ} (h : lenOK D a b c = true) : (if c ≤ 5 then (look 0 D.fe c : ℝ) else 0) + ((if a ≤ 5 then 0 else (look 0 D.fe a : ℝ)) + (if b ≤ 5 then 0 else (look 0 D.fe b : ℝ))) ≤ (look 0 D.ca (k3 a b c) : ℝ) + D.bu := by
  have h := Nat.ble_eq.mp h
  simp only [low_eq, high_eq] at h
  have h := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h
  split_ifs at h ⊢ <;> linarith

/-- the list of the places and the degrees -/
def Jof (c dg : ℕ) : List (ℕ × ℕ) := (List.range c).map fun i => (i, dgr dg i)
theorem fold_range (g : ℕ × ℕ → ℕ) : (Jof c dg).foldr (fun j s => g j + s) 0 = ∑ i ∈ range c, g (i, dgr dg i) := by
  have a : ∀ l : List (ℕ × ℕ), l.foldr (fun j s => g j + s) 0 = (l.map g).sum := fun l => by induction l <;> simp [*]
  have b : ∀ (f : ℕ → ℕ) n, ((List.range n).map f).sum = ∑ i ∈ range n, f i := fun f n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [a, Jof, List.map_map, b]; rfl
/-- what a line of degree `a` brings, less what it costs -/
def net (E : Fee) (D : Du) (c dg q r a : ℕ) : ℝ := (if a = r then 2 * ((D.al : ℝ) - D.B) else 0) + ∑ j ∈ range c, (look 0 D.sm (k2 a (dgr dg j)) : ℝ) * ((cnt q j - if dgr dg j = a then 1 else 0 : ℕ) : ℝ) +
  2 * (a * ((look D.B D.de a : ℝ) - D.B)) - (if a ≤ 5 then 2 else 4) * ((look 0 D.fe a : ℝ) * E.star a)
theorem rhs_real (h : rhsOK E D r (Jof c dg) q = true) : 8 * (D.bu : ℝ) * E.bud + ∑ i ∈ range c, 2 * (cnt q i : ℝ) * net E D c dg q r (dgr dg i) < 0 := by
  have h := Nat.succ_le_of_lt (Nat.ble_eq.mp h)
  rw [fold_range fun j => cnt q j.1 * gain D r q (Jof c dg) j.2, fold_range fun j => cnt q j.1 * cost E D r j.2] at h
  have h := (Nat.cast_lt (α := ℝ)).mpr (Nat.lt_of_succ_le h)
  push_cast at h
  have n : ∀ i, net E D c dg q r (dgr dg i) = (gain D r q (Jof c dg) (dgr dg i) : ℝ) - cost E D r (dgr dg i) := fun i => by
    unfold gain cost net
    rw [fold_range fun j => look 0 D.sm (k2 (dgr dg i) j.2) * (cnt q j.1 - iff j.2 (dgr dg i) 1)]
    simp only [iff_eq, low_eq, high_eq]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_mul]
    push_cast
    split_ifs <;> ring
  simp only [n, mul_sub, sum_sub_distrib]
  have two (f : ℕ → ℝ) : ∑ i ∈ range c, 2 * (cnt q i : ℝ) * f i = 2 * ∑ i ∈ range c, (cnt q i : ℝ) * f i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [two, two]
  linarith

/-- a sum over the vertices is a sum over the degrees -/
theorem class_sum (k : IsClass T c dg q) (nd : ∀ i < c, ∀ j < c, dgr dg i = dgr dg j → i = j) (φ : ℕ → ℝ) : ∑ v, φ (T.nbr v).card = ∑ i ∈ range c, 2 * (cnt q i : ℝ) * φ (dgr dg i) := by
  have e : ∀ v, φ (T.nbr v).card = ∑ i ∈ range c, if (T.nbr v).card = dgr dg i then φ (dgr dg i) else 0 := fun v => by
    obtain ⟨i, hi, e⟩ := k.1 v
    rw [sum_eq_single i, if_pos e, e]
    · intro j hj ne
      exact if_neg fun f => ne (nd j (mem_range.mp hj) i hi (f.symm.trans e))
    · exact fun h => absurd (mem_range.mpr hi) h
  rw [sum_congr rfl fun v _ => e v, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, k.2 i (mem_range.mp hi)]
  push_cast; ring

/-- the neighbours of `x`, two lines are joined at most once -/
theorem once_ok (Q : Quo T τ) (k : IsClass T c dg q) (f : ℕ → ℕ → ℝ) (f0 : ∀ a b, 0 ≤ f a b) (x : Fin N) :
    ∑ u ∈ T.nbr x, f (T.nbr x).card (T.nbr u).card ≤ ∑ j ∈ range c, f (T.nbr x).card (dgr dg j) * ((cnt q j - if dgr dg j = (T.nbr x).card then 1 else 0 : ℕ) : ℝ) := by
  have e : ∀ u ∈ T.nbr x, f (T.nbr x).card (T.nbr u).card ≤ ∑ j ∈ range c, if (T.nbr u).card = dgr dg j then f (T.nbr x).card (dgr dg j) else 0 := fun u _ => by
    obtain ⟨i, hi, e⟩ := k.1 u
    refine le_trans ?_ (single_le_sum (f := fun j => if (T.nbr u).card = dgr dg j then f (T.nbr x).card (dgr dg j) else 0) (fun j _ => ?_) (mem_range.mpr hi))
    · rw [if_pos e, e]
    · split_ifs
      · exact f0 _ _
      · exact le_refl _
  refine (sum_le_sum e).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (f0 _ _)
  have n := near Q k x (mem_range.mp hj)
  rw [Nat.cast_le]
  simp only [eq_comm (a := dgr dg j)]
  omega

/-- **No triangulation** of the class `q` without a star of `Ws`, if the test is true -/
theorem noMap {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {pr : Rows.Sparse.Prices} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (B : Rows.Sparse.Bounds pr T c0 Y)
    (k : IsClass T c dg q) (nd : ∀ i < c, ∀ j < c, dgr dg i = dgr dg j → i = j) {Ws : List (List ℕ)} (hW : ∀ W ∈ Ws, W.length = r ∧ ∀ a ∈ W, a < 16)
    (ok : listOK ⟨pr.cap, pr.budget, pr.star⟩ X (bitsK (clos Ws Ws.length)) r (Jof c dg) q D = true) (no : ∀ W ∈ Ws, ¬ Occ T W)
    (hX : ∀ v u, T.edge v u → (T.nbr v).card = r → X (Gen.val (T.word v u)) ≠ true) : False := by
  have Q : Quo T τ := ⟨H.reg, H.linked, H.map, H.anti.inv, H.not_tau h0 h2, fun e => H.not_both h0 h2 e⟩
  have hJ : Has c dg (Jof c dg) := fun i hi => List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  unfold listOK at ok
  rw [Bool.and_eq_true, Bool.and_eq_true] at ok
  obtain ⟨ok1, ok2, ok3⟩ := ok
  -- the edges and the faces
  have tri : ∀ x u, T.edge x u → edgeOK D r (T.nbr x).card (T.nbr u).card = true ∧ faceOK D pr.cap r (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card = true ∧
      lenOK D (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card = true := fun x u e => by
    have F := face_fit Q k e
    obtain ⟨i, hi, ei⟩ := k.1 x
    obtain ⟨j, hj, ej⟩ := k.1 u
    obtain ⟨l, hl, el⟩ := k.1 (T.turn x u)
    rw [ei, ej, el] at F ⊢
    have p0 : 0 < cnt q j := lt_of_lt_of_le (List.count_pos_iff.mpr (by simp)) (F j hj)
    obtain ⟨p1, F⟩ := fit_cons hi F
    obtain ⟨p2, F⟩ := fit_cons hj F
    obtain ⟨p3, -⟩ := fit_cons hl F
    have nz {m : ℕ} (h : 0 < m) : Nat.beq m 0 = false := by cases m with | zero => omega | succ m => rfl
    have a := List.all_eq_true.mp ok2 _ (hJ i hi)
    rw [nz p1, Bool.false_or] at a
    have a := List.all_eq_true.mp a _ (hJ j hj)
    rw [nz p0, Bool.false_or, Bool.and_eq_true] at a
    obtain ⟨a1, a⟩ := a
    have a := List.all_eq_true.mp a _ (hJ l hl)
    rw [nz p2, nz p3, Bool.false_or, Bool.false_or, Bool.and_eq_true] at a
    exact ⟨a1, a⟩
  -- the stars
  have star : ∀ v, (T.nbr v).card = r → 0 ≤ ((D.al : ℝ) - D.B) + ∑ u ∈ T.nbr v, (((look D.B D.sp (T.nbr u).card : ℝ) - D.B) + ((look D.B D.co (k2 (T.nbr u).card (T.nbr (T.turn u v)).card) : ℝ) - D.B)) := fun v hv => by
    obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := H.reg.degree v; omega)
    have e := mem_nbr.mp hu
    obtain ⟨a, l, w, len, sum⟩ := star_sum (D := D) H.reg e
    have L := word_let k v u
    have F : Fit' c dg q (a :: l) := fun i hi => by rw [← w]; exact (List.count_le_count_cons).trans (word_fit Q k e i hi)
    rw [w] at L
    rcases stars_ok hJ ok3 (len.trans hv) L F with x | x | x
    · have x := (Nat.cast_le (α := ℝ)).mpr x
      rw [Nat.add_assoc, sum] at x
      push_cast at x
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hv] at x ⊢
      linarith
    · obtain ⟨W, hw, x⟩ := clos_ok (Ws := Ws) (i := Ws.length) (r := r) (fun W h => hW W (List.mem_of_mem_take h)) (by rw [List.length_cons, len, hv]) (fun b hb => by
        obtain ⟨i, -, rfl⟩ := L b hb; exact Nat.mod_lt _ (by norm_num)) x
      rw [← w] at x
      exact (no W (List.mem_of_mem_take hw) (same_ok Q e x)).elim
    · rw [← w] at x
      exact (hX v u e hv x).elim
  -- the lengths
  have ex0 : ∀ x u, T.edge x u → 0 ≤ Rows.ex c0 Y x u := fun x u e => div_nonneg (sub_nonneg.mpr (s.2 x u (H.reg.ne e))) (by linarith)
  have pos : ∀ v, 0 ≤ ∑ u ∈ T.nbr v, if (T.nbr v).card ≤ 5 then Rows.ex c0 Y (T.turn u v) u else Rows.ex c0 Y v u := fun v => sum_nonneg fun u hu => by
    have e := mem_nbr.mp hu
    split_ifs
    · exact ex0 _ _ (H.reg.corner (H.reg.rev e)).c.edge
    · exact ex0 _ _ e
  have st : ∀ v, (pr.star (T.nbr v).card : ℝ) ≤ 1000000 * ∑ u ∈ T.nbr v, if (T.nbr v).card ≤ 5 then Rows.ex c0 Y (T.turn u v) u else Rows.ex c0 Y v u := fun v => by
    rcases Nat.eq_zero_or_pos (pr.star (T.nbr v).card) with z | z
    · rw [z, Nat.cast_zero]; exact mul_nonneg (by norm_num) (pos v)
    · exact B.star v z
  have W := weigh H.reg (rt := r) (d := fun v => (T.nbr v).card) (fun _ => rfl) (ex := fun x u => 1000000 * Rows.ex c0 Y x u) (fun x u => by simp only [Rows.ex, real_inner_comm (Y u) (Y x)])
    (cap := pr.cap) (bud := pr.budget) (star := fun a => pr.star a) (al := (D.al : ℝ) - D.B) (bu := D.bu) (σ := fun a => (look D.B D.sp a : ℝ) - D.B) (δ := fun a => (look D.B D.de a : ℝ) - D.B)
    (fe := fun a => look 0 D.fe a) (M := fun a => ∑ j ∈ range c, (look 0 D.sm (k2 a (dgr dg j)) : ℝ) * ((cnt q j - if dgr dg j = a then 1 else 0 : ℕ) : ℝ))
    (κ := fun a b => (look D.B D.co (k2 a b) : ℝ) - D.B) (s := fun a b => (look D.B D.si (k2 a b) : ℝ) - D.B) (sm := fun a b => look 0 D.sm (k2 a b)) (cd := fun a b c => look 0 D.ca (k3 a b c))
    (Nat.cast_nonneg _) (fun _ _ _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (fun x u e => mul_nonneg (by norm_num) (ex0 x u e))
    (fun x u e => (mul_le_mul_of_nonneg_left (Rows.ex_lt H h0 h1 e).le (by norm_num)).trans B.cap) (by simp only [← mul_sum]; exact B.budget)
    (fun v h => by have := st v; simp only [if_pos h] at this; simpa only [← mul_sum] using this) (fun v h => by have := st v; simp only [if_neg h] at this; simpa only [← mul_sum] using this)
    (once_ok Q k (fun a b => look 0 D.sm (k2 a b)) fun _ _ => Nat.cast_nonneg _) star (fun x u e => edge_real (tri x u e).1) (fun x u e => face_real (tri x u e).2.1) (fun x u e => len_real (tri x u e).2.2)
  have z := rhs_real ok1
  rw [← class_sum k nd] at z
  unfold net at z
  exact absurd W (not_le.mpr z)

/-! ### A family -/
/-- the star with the number `v` does not occur: the facts about the degrees around a vertex (Lines/DegWord.lean) -/
def never (tips : List (ℕ × ℕ × ℕ)) (low r v : ℕ) : Bool := Word.bad tips Fours.cap low (r * 16 ^ r + v)
theorem enc_val (w : List ℕ) : enc w = w.length * 16 ^ w.length + Gen.val w := by
  have h : ∀ (w : List ℕ) (k : ℕ), w.foldl (fun k d => 16 * k + d) k = k * 16 ^ w.length + w.foldl (fun k d => 16 * k + d) 0 := fun w => by
    induction w with
    | nil => intro k; simp
    | cons a l ih => intro k; rw [List.foldl_cons, List.foldl_cons, ih (16 * k + a), ih (16 * 0 + a), List.length_cons, pow_succ]; ring
  exact h w w.length
/-- the test for all lists of a family; `Ds`: the lists with their weights -/
def coverOK (E : Fee) (tips : List (ℕ × ℕ × ℕ)) (low : ℕ) (Ws : List (List ℕ)) (r c dg : ℕ) (J : List (ℕ × ℕ)) (Ds : List (ℕ × Du)) : Bool :=
  decide (J = Jof c dg) && ((List.range c).all (fun i => (List.range c).all fun j => i == j || !(dgr dg i == dgr dg j)) && ((Ws.all fun W => W.length == r && W.all (· < 16)) &&
    Tammes.FaceK.force (bitsK (clos Ws Ws.length)) fun S => Ds.all fun p => listOK E (never tips low r) S r J p.1 p.2))
/-- **One map**: a triangulation of a class of the list `Ds` has one of the stars `Ws` -/
theorem cover_class {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {pr : Rows.Sparse.Prices} (H : IsHullA τ T c0 Y R g) (s : Sep c0 Y) (B : Rows.Sparse.Bounds pr T c0 Y)
    {tips : List (ℕ × ℕ × ℕ)} {low : ℕ} (F : StarFacts T tips Fours.cap low) (d11 : ∀ v, (T.nbr v).card ≤ 11)
    (k : IsClass T c dg q) {Ws : List (List ℕ)} {Ds : List (ℕ × Du)} (hq : q ∈ Ds.map Prod.fst) (ok : coverOK ⟨pr.cap, pr.budget, pr.star⟩ tips low Ws r c dg J Ds = true) : ∃ W ∈ Ws, Occ T W := by
  by_contra no
  push Not at no
  unfold coverOK at ok
  simp only [forceB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at ok
  obtain ⟨rfl, nd, hW, ok⟩ := ok
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  refine noMap h0 h1 h2 H s B k (fun i hi j hj e => (nd i hi j hj).resolve_right fun f => f e) hW (ok p hp) no fun v u e hv x => ?_
  have wl := word_length (T := T) v u
  refine Word.bad_ok H.reg F d11 x v u e ?_
  have := enc_fit (w := T.word v u) (fun a ha => ?_) (by rw [wl]; have := d11 v; omega)
  · rw [enc_val, wl] at this
    rw [← hv]; exact this
  · unfold Atlas.word at ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
    have := d11 (T.ringAt v u j); omega
/-- **The hypothesis `cov` of the join**: every triangulation of the family has one of the stars `Ws` -/
theorem cover {n : ℕ} {h : N = n + n} [NeZero N] {c0 : ℝ} {Dm low : ℕ} {qs : List ℕ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (h2 : 1 ≤ 2 * c0 ^ 2) {pr : Rows.Sparse.Prices} (d11 : Dm ≤ 11)
    (bnd : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHullA (tau h) T c0 Y R g → Sep c0 Y → Rows.Sparse.Bounds pr T c0 Y) {Ws : List (List ℕ)} {Ds : List (ℕ × Du)}
    (hq : qs.all (fun q => (Ds.map Prod.fst).contains q) = true) (ok : coverOK ⟨pr.cap, pr.budget, pr.star⟩ [] low Ws r c dg J Ds = true) : ∀ T, InF h c0 Dm low c dg qs T → ∃ W ∈ Ws, Occ T W := by
  rintro T ⟨Y, R, g, H, s, K, q, hqs, k⟩
  exact cover_class h0 h1 h2 H s (bnd H s) K.stars (fun v => (K.hi v).trans d11) k (List.contains_iff_mem.mp (List.all_eq_true.mp hq q hqs)) ok
end Lines.Count
end
#print axioms Lines.Count.cover

import Lines.SatCountK
import Tammes.GenPrice
import Lines.SrchStar
import Lines.Low3Cfg
import Lines.SparseLGeom
import Lines.Total18
import Lines.Fam18R

/-! # Counting the stars of a degree: soundness

`weigh`: the weighted count, for any triangulation with lengths `ex` of the edges. Every weight is counted once around the centres, once along the edges, once around the triangles: the sums over the darts agree
(`sum_turn`, `sum_dart_revR`), and what is left is a sum over the vertices that depends only on the numbers of the degrees.
`noMap`: a triangulation of the class `q` that has none of the stars `Ws` does not exist, if `listOK` is true. `cover`: every triangulation of a family has one of the stars `Ws`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Count
open Tammes Hull27 Hull27.Atlas Lines.Gen Lines.Price
open Tammes.Gen (sum_turn)
open Lines.Low3 (sum_dart_revR)
variable {N : ℕ} {T : Atlas N}

/-! ### Sums over the darts -/
theorem dsum_rot (r : T.Regular) (f : Fin N → Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, f u (T.turn x u) x = ∑ x, ∑ u ∈ T.nbr x, f x u (T.turn x u) := by
  rw [← sum_turn r fun x u => f x u (T.turn x u)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u hu => ?_
  rw [(r.corner (mem_nbr.mp hu)).b.next]
theorem dsum_mid (r : T.Regular) (f : Fin N → Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, f u x (T.turn u x) = ∑ x, ∑ u ∈ T.nbr x, f x u (T.turn x u) :=
  sum_dart_revR r fun x u => f x u (T.turn x u)
theorem dsum_le {f g : Fin N → Fin N → ℝ} (h : ∀ x u, T.edge x u → f x u ≤ g x u) : ∑ x, ∑ u ∈ T.nbr x, f x u ≤ ∑ x, ∑ u ∈ T.nbr x, g x u :=
  sum_le_sum fun x _ => sum_le_sum fun u hu => h x u (mem_nbr.mp hu)
theorem dsum_add (f g : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, (f x u + g x u) = ∑ x, ∑ u ∈ T.nbr x, f x u + ∑ x, ∑ u ∈ T.nbr x, g x u := by simp only [sum_add_distrib]
theorem dsum_mul (a : ℝ) (f : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, a * f x u = a * ∑ x, ∑ u ∈ T.nbr x, f x u := by simp only [mul_sum]

/-- **The weighted count** -/
theorem weigh (r : T.Regular) {rt : ℕ} {d : Fin N → ℕ} (dc : ∀ v, (T.nbr v).card = d v) {ex : Fin N → Fin N → ℝ} (sym : ∀ x u, ex u x = ex x u) {cap bud : ℝ} {star : ℕ → ℝ}
    {al bu : ℝ} {σ δ fe M : ℕ → ℝ} {κ s sm : ℕ → ℕ → ℝ} {cd : ℕ → ℕ → ℕ → ℝ} (bu0 : 0 ≤ bu) (cd0 : ∀ a b c, 0 ≤ cd a b c) (fe0 : ∀ a, 0 ≤ fe a)
    (ex0 : ∀ x u, T.edge x u → 0 ≤ ex x u) (exc : ∀ x u, T.edge x u → ex x u ≤ cap) (tot : ∑ x, ∑ u ∈ T.nbr x, ex x u ≤ 4 * bud)
    (lo : ∀ v, d v ≤ 5 → star (d v) ≤ ∑ u ∈ T.nbr v, ex (T.turn u v) u) (hi : ∀ v, ¬ d v ≤ 5 → star (d v) ≤ ∑ u ∈ T.nbr v, ex v u)
    (once : ∀ x, ∑ u ∈ T.nbr x, sm (d x) (d u) ≤ M (d x))
    (cW : ∀ v, d v = rt → 0 ≤ al + ∑ u ∈ T.nbr v, (σ (d u) + κ (d u) (d (T.turn u v))))
    (cE : ∀ x u, T.edge x u → 2 * s (d x) (d u) + ((if d x = rt then σ (d u) else 0) + (if d u = rt then σ (d x) else 0)) ≤ sm (d x) (d u) + (δ (d x) + δ (d u)))
    (cF : ∀ x u, T.edge x u → (if d x = rt then κ (d (T.turn x u)) (d u) else 0) + ((if d u = rt then κ (d x) (d (T.turn x u)) else 0) + (if d (T.turn x u) = rt then κ (d u) (d x) else 0)) +
      cap * (cd (d x) (d u) (d (T.turn x u)) + (cd (d u) (d (T.turn x u)) (d x) + cd (d (T.turn x u)) (d x) (d u))) ≤ s (d x) (d u) + (s (d u) (d (T.turn x u)) + s (d (T.turn x u)) (d x)))
    (cL : ∀ x u, T.edge x u → (if d (T.turn x u) ≤ 5 then fe (d (T.turn x u)) else 0) + ((if d x ≤ 5 then 0 else fe (d x)) + (if d u ≤ 5 then 0 else fe (d u))) ≤ cd (d x) (d u) (d (T.turn x u)) + bu) :
    0 ≤ 8 * bu * bud + ∑ v, ((if d v = rt then 2 * al else 0) + M (d v) + 2 * (d v * δ (d v)) - (if d v ≤ 5 then 2 else 4) * (fe (d v) * star (d v))) := by
  -- the centres
  have s1 : 0 ≤ ∑ v, (if d v = rt then al else 0) + (∑ v, ∑ u ∈ T.nbr v, (if d v = rt then σ (d u) else 0) + ∑ v, ∑ u ∈ T.nbr v, (if d v = rt then κ (d u) (d (T.turn u v)) else 0)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_nonneg fun v _ => ?_
    by_cases h : d v = rt
    · have := cW v h
      rw [sum_add_distrib] at this
      simpa only [if_pos h] using this
    · simp only [if_neg h, sum_const_zero, add_zero, le_refl]
  have k1 := dsum_mid r fun x u v => if d u = rt then κ (d x) (d v) else 0
  have k3 := dsum_rot r fun x u v => if d u = rt then κ (d x) (d v) else 0
  have k2 := dsum_rot r fun x u v => if d v = rt then κ (d u) (d x) else 0
  have p1 := sum_dart_revR r fun x u => if d x = rt then σ (d u) else 0
  -- the edges
  have s2 := dsum_le cE
  simp only [dsum_add, dsum_mul] at s2
  -- the triangles
  have s3 := dsum_le cF
  simp only [dsum_add, dsum_mul] at s3
  have q2 := dsum_rot r fun x u _ => s (d x) (d u)
  have q3 := dsum_rot r fun x u v => s (d u) (d v)
  have c2 := dsum_rot r fun x u v => cd (d x) (d u) (d v)
  have c3 := dsum_rot r fun x u v => cd (d u) (d v) (d x)
  -- the lengths
  have s4 := dsum_le (T := T) (f := fun x u => ((if d (T.turn x u) ≤ 5 then fe (d (T.turn x u)) else 0) + ((if d x ≤ 5 then 0 else fe (d x)) + (if d u ≤ 5 then 0 else fe (d u)))) * ex x u)
    (g := fun x u => cap * cd (d x) (d u) (d (T.turn x u)) + bu * ex x u) fun x u e => by
      have a := mul_le_mul_of_nonneg_right (cL x u e) (ex0 x u e)
      have b := mul_le_mul_of_nonneg_left (exc x u e) (cd0 (d x) (d u) (d (T.turn x u)))
      linarith
  simp only [add_mul, dsum_add, dsum_mul] at s4
  have t := mul_le_mul_of_nonneg_left tot bu0
  -- the prices
  have f1 : ∑ v, (if d v ≤ 5 then fe (d v) * star (d v) else 0) ≤ ∑ x, ∑ u ∈ T.nbr x, (if d (T.turn x u) ≤ 5 then fe (d (T.turn x u)) else 0) * ex x u := by
    rw [← dsum_rot r fun x u v => (if d v ≤ 5 then fe (d v) else 0) * ex x u, ← dsum_rot r fun x u v => (if d x ≤ 5 then fe (d x) else 0) * ex u v,
      ← dsum_mid r fun x u v => (if d u ≤ 5 then fe (d u) else 0) * ex v x]
    refine sum_le_sum fun v _ => ?_
    by_cases h : d v ≤ 5
    · simp only [if_pos h, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (lo v h) (fe0 _)
    · simp only [if_neg h, zero_mul, sum_const_zero, le_refl]
  have f2 : ∑ v, (if d v ≤ 5 then 0 else fe (d v) * star (d v)) ≤ ∑ x, ∑ u ∈ T.nbr x, (if d x ≤ 5 then 0 else fe (d x)) * ex x u := by
    refine sum_le_sum fun v _ => ?_
    by_cases h : d v ≤ 5
    · simp only [if_pos h, zero_mul, sum_const_zero, le_refl]
    · simp only [if_neg h, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hi v h) (fe0 _)
  have f3 := sum_dart_revR r fun x u => (if d x ≤ 5 then 0 else fe (d x)) * ex x u
  simp only [sym] at f3
  -- the vertices
  have d1 : ∑ x, ∑ u ∈ T.nbr x, δ (d x) = ∑ v, d v * δ (d v) := sum_congr rfl fun x _ => by rw [sum_const, nsmul_eq_mul, dc]
  have d2 := sum_dart_revR r fun x _ => δ (d x)
  have m : ∑ x, ∑ u ∈ T.nbr x, sm (d x) (d u) ≤ ∑ v, M (d v) := sum_le_sum fun x _ => once x
  have g : ∑ v, ((if d v = rt then 2 * al else 0) + M (d v) + 2 * (d v * δ (d v)) - (if d v ≤ 5 then 2 else 4) * (fe (d v) * star (d v))) =
      2 * ∑ v, (if d v = rt then al else 0) + ∑ v, M (d v) + 2 * ∑ v, d v * δ (d v) - (2 * ∑ v, (if d v ≤ 5 then fe (d v) * star (d v) else 0) + 4 * ∑ v, (if d v ≤ 5 then 0 else fe (d v) * star (d v))) := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  rw [g]
  rw [d2] at s2
  rw [c3, c2] at s3
  linarith

/-! ### The numbers of the degrees -/
variable {τ : Equiv.Perm (Fin N)} {c dg q r : ℕ}
/-- the neighbours of `x` of a degree, and `x` itself, are different lines -/
theorem near (E : Quo T τ) (k : IsClass T c dg q) (x : Fin N) {i : ℕ} (hi : i < c) :
    ((T.nbr x).filter fun u => (T.nbr u).card = dgr dg i).card + (if (T.nbr x).card = dgr dg i then 1 else 0) ≤ cnt q i := by
  set S := (insert x (T.nbr x)).filter fun u => (T.nbr u).card = dgr dg i with hS
  have e : S.card = ((T.nbr x).filter fun u => (T.nbr u).card = dgr dg i).card + (if (T.nbr x).card = dgr dg i then 1 else 0) := by
    have nx : x ∉ (T.nbr x).filter fun u => (T.nbr u).card = dgr dg i := fun h => E.reg.ne (mem_nbr.mp (mem_filter.mp h).1) rfl
    rw [hS, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem nx]
    · rfl
  have dis : Disjoint S (S.image τ) := by
    rw [disjoint_left]
    intro y hy hz
    obtain ⟨z, zS, rfl⟩ := mem_image.mp hz
    have a := mem_insert.mp (mem_filter.mp hy).1
    have b := mem_insert.mp (mem_filter.mp zS).1
    rcases a with a | a <;> rcases b with b | b
    · subst b; exact E.no_fix z a.symm
    · exact E.both (mem_nbr.mp b) (by rw [a]; exact absurd (mem_nbr.mp b) (fun f => E.loop z (E.reg.rev (by rw [a]; exact f))))
    · subst b; exact E.loop z (mem_nbr.mp a)
    · exact E.both (mem_nbr.mp b) (mem_nbr.mp a)
  have sub : S ∪ S.image τ ⊆ univ.filter fun v => (T.nbr v).card = dgr dg i := by
    intro y hy
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hy with h | h
    · exact (mem_filter.mp h).2
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
      rw [E.map.degree E.inv]; exact (mem_filter.mp hz).2
  have := card_le_card sub
  rw [card_union_of_disjoint dis, card_image_of_injective _ τ.injective, k.2 i hi, e] at this
  omega

/-- the letters are degrees of the class -/
def Lett (c dg : ℕ) (w : List ℕ) : Prop := ∀ a ∈ w, ∃ i < c, a = dgr dg i
/-- the word fits the numbers of the degrees -/
def Fit' (c dg q : ℕ) (w : List ℕ) : Prop := ∀ i < c, w.count (dgr dg i) ≤ cnt q i
theorem fit_cons {i : ℕ} {l : List ℕ} (hi : i < c) (f : Fit' c dg q (dgr dg i :: l)) : 0 < cnt q i ∧ Fit' c dg (q - 256 ^ i) l := by
  have p : 0 < cnt q i := by have := f i hi; rw [List.count_cons_self] at this; omega
  refine ⟨p, fun j hj => ?_⟩
  rw [cnt_sub p]
  split_ifs with e
  · subst e; have := f j hj; rw [List.count_cons_self] at this; omega
  · exact (List.count_le_count_cons).trans (f j hj)

/-! ### The words -/
theorem count_range (g : ℕ → ℕ) (a : ℕ) : ∀ n, ((List.range n).map g).count a = ((range n).filter fun i => g i = a).card
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.count_append, count_range g a n, range_add_one, filter_insert, List.map_singleton, List.count_singleton]
    have : n ∉ (range n).filter fun i => g i = a := fun h => by simp at h
    by_cases h : g n = a
    · rw [if_pos h, card_insert_of_notMem this, if_pos (by simpa using h)]
    · rw [if_neg h, if_neg (by simpa using h), add_zero]
theorem count_word (R : T.Regular) {v u : Fin N} (e : T.edge v u) (a : ℕ) : (T.word v u).count a = ((T.nbr v).filter fun x => (T.nbr x).card = a).card := by
  unfold Atlas.word
  rw [count_range fun i => (T.nbr (T.ringAt v u i)).card]
  conv_rhs => rw [← ringAt_image R e, filter_image]
  rw [card_image_of_injOn]
  exact (ringAt_injOn R e).mono fun i hi => (mem_filter.mp hi).1
theorem word_fit (E : Quo T τ) (k : IsClass T c dg q) {v u : Fin N} (e : T.edge v u) : Fit' c dg q ((T.nbr v).card :: T.word v u) := fun i hi => by
  rw [List.count_cons, count_word E.reg e]
  simpa using near E k v hi
theorem word_let (k : IsClass T c dg q) (v u : Fin N) : Lett c dg (T.word v u) := fun a ha => by
  unfold Atlas.word at ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
  exact k.1 _
/-- the three vertices of a face -/
theorem face_fit (E : Quo T τ) (k : IsClass T c dg q) {x u : Fin N} (e : T.edge x u) : Fit' c dg q [(T.nbr x).card, (T.nbr u).card, (T.nbr (T.turn x u)).card] := fun i hi => by
  have t := E.reg.corner e
  have ne : u ≠ T.turn x u := E.reg.ne t.b.edge
  have := near E k x hi
  have s : ({u, T.turn x u} : Finset (Fin N)) ⊆ T.nbr x := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_nbr.mpr e
    · rw [mem_singleton.mp hy]; exact mem_nbr.mpr (E.reg.rev t.c.edge)
  have b := card_le_card (filter_subset_filter (fun y => (T.nbr y).card = dgr dg i) s)
  rw [card_filter, sum_pair ne] at b
  simp only [List.count_cons, List.count_nil, beq_iff_eq]
  omega

/-! ### The test -/
variable {D : Du} {X : ℕ → Bool} {S : ℕ} {J : List (ℕ × ℕ)}
theorem iff_eq (a b x : ℕ) : iff a b x = if a = b then x else 0 := by
  unfold iff
  by_cases h : a = b
  · rw [if_pos h, (show Nat.beq a b = true by rw [Nat.beq_eq]; exact h)]
  · rw [if_neg h, Bool.eq_false_iff.mpr fun k => h (Nat.eq_of_beq_eq_true k)]
theorem low_eq (a x : ℕ) : low a x = if a ≤ 5 then x else 0 := by
  unfold low
  by_cases h : a ≤ 5
  · rw [if_pos h, Nat.ble_eq.mpr h]
  · rw [if_neg h, Bool.eq_false_iff.mpr fun k => h (Nat.ble_eq.mp k)]
theorem high_eq (a x : ℕ) : high a x = if a ≤ 5 then 0 else x := by
  unfold high
  by_cases h : a ≤ 5
  · rw [if_pos h, Nat.ble_eq.mpr h]
  · rw [if_neg h, Bool.eq_false_iff.mpr fun k => h (Nat.ble_eq.mp k)]

/-- the weight of the rest of a word: first letter `f`, last letter `p` -/
def wr (D : Du) (f : ℕ) : ℕ → List ℕ → ℕ
  | p, [] => look D.B D.co (k2 p f)
  | p, a :: l => look D.B D.sp a + look D.B D.co (k2 p a) + wr D f a l
/-- the list `J` holds the places and the degrees of the class -/
def Has (c dg : ℕ) (J : List (ℕ × ℕ)) : Prop := ∀ i < c, (i, dgr dg i) ∈ J
theorem walk_ok (hJ : Has c dg J) {f t : ℕ} : ∀ (w : List ℕ) (p v s q : ℕ), walk D X S f t J w.length p v s q = true → Lett c dg w → Fit' c dg q w →
    t ≤ s + wr D f p w ∨ (S >>> w.foldl (fun k d => 16 * k + d) v) % 2 = 1 ∨ X (w.foldl (fun k d => 16 * k + d) v) = true
  | [], p, v, s, q, h, _, _ => by
    have h : (Nat.ble t (Nat.add s (look D.B D.co (k2 p f))) || (Nat.beq (Nat.mod (Nat.shiftRight S v) 2) 1 || X v)) = true := h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    exact h.imp (fun h => Nat.ble_eq.mp h) (fun h => h.imp (fun h => Nat.eq_of_beq_eq_true h) id)
  | a :: l, p, v, s, q, h, L, F => by
    obtain ⟨i, hi, rfl⟩ := L a List.mem_cons_self
    obtain ⟨p0, F'⟩ := fit_cons hi F
    have h := List.all_eq_true.mp (show (J.all fun j => Nat.beq (cnt q j.1) 0 || walk D X S f t J l.length j.2 (16 * v + j.2) (s + (look D.B D.sp j.2 + look D.B D.co (k2 p j.2))) (q - 256 ^ j.1)) = true from h) _ (hJ i hi)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd (Nat.eq_of_beq_eq_true h) (by simpa using p0.ne')
    · have := walk_ok hJ l _ _ _ _ h (fun b hb => L b (List.mem_cons_of_mem _ hb)) F'
      rw [List.foldl_cons]
      exact this.imp (fun h => by simp only [wr]; dsimp only at h; omega) id
theorem stars_ok (hJ : Has c dg J) (h : starsOK D X S r J q = true) {a : ℕ} {l : List ℕ} (len : l.length + 1 = r) (L : Lett c dg (a :: l)) (F : Fit' c dg q (a :: l)) :
    (2 * r + 1) * D.B ≤ D.al + look D.B D.sp a + wr D a a l ∨ (S >>> Gen.val (a :: l)) % 2 = 1 ∨ X (Gen.val (a :: l)) = true := by
  obtain ⟨i, hi, rfl⟩ := L a List.mem_cons_self
  obtain ⟨p0, F'⟩ := fit_cons hi F
  have h := List.all_eq_true.mp h _ (hJ i hi)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (Nat.eq_of_beq_eq_true h) (by simpa using p0.ne')
  · rw [show r - 1 = l.length by omega] at h
    have := walk_ok hJ l _ _ _ _ h (fun b hb => L b (List.mem_cons_of_mem _ hb)) F'
    unfold Gen.val
    rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    exact this
theorem wr_sum (g : ℕ → ℕ) (f : ℕ) : ∀ m j, wr D f (g j) ((List.range m).map fun i => g (j + 1 + i)) =
    ∑ i ∈ range m, (look D.B D.sp (g (j + 1 + i)) + look D.B D.co (k2 (g (j + i)) (g (j + i + 1)))) + look D.B D.co (k2 (g (j + m)) f)
  | 0, j => by simp [wr]
  | m + 1, j => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    have := wr_sum g f m (j + 1)
    simp only [wr, Function.comp_def, Nat.succ_eq_add_one]
    rw [show (fun i => g (j + 1 + (i + 1))) = fun i => g (j + 1 + 1 + i) from funext fun i => by congr 1; omega]
    simp only [add_zero]
    rw [this, show j + 1 + m = j + (m + 1) by omega]
    rw [sum_congr rfl fun i _ => by rw [show j + 1 + 1 + i = j + 1 + (i + 1) by omega, show j + 1 + i = j + (i + 1) by omega]]
    ring
/-- the weight of a star, as a sum over the neighbours -/
theorem star_sum (R : T.Regular) {v u : Fin N} (e : T.edge v u) : ∃ a l, T.word v u = a :: l ∧ l.length + 1 = (T.nbr v).card ∧
    look D.B D.sp a + wr D a a l = ∑ x ∈ T.nbr v, (look D.B D.sp (T.nbr x).card + look D.B D.co (k2 (T.nbr x).card (T.nbr (T.turn x v)).card)) := by
  obtain ⟨m, hm⟩ : ∃ m, (T.nbr v).card = m + 1 := ⟨(T.nbr v).card - 1, by have := R.degree v; omega⟩
  set g : ℕ → ℕ := fun i => (T.nbr (T.ringAt v u i)).card with hg
  refine ⟨g 0, (List.range m).map fun i => g (0 + 1 + i), ?_, ?_, ?_⟩
  · unfold Atlas.word
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    show g (i + 1) = g (0 + 1 + i)
    congr 1; omega
  · rw [List.length_map, List.length_range, hm]
  · conv_rhs => rw [← ringAt_image R e, sum_image fun x hx y hy h => ringAt_injOn R e hx hy h, hm]
    rw [wr_sum, sum_add_distrib, sum_add_distrib, sum_range_succ' (fun i => look D.B D.sp (T.nbr (T.ringAt v u i)).card), sum_range_succ (fun i => look D.B D.co (k2 (T.nbr (T.ringAt v u i)).card (T.nbr (T.turn (T.ringAt v u i) v)).card))]
    have per : g 0 = (T.nbr (T.turn (T.ringAt v u m) v)).card := by
      rw [← ringAt_succ, ← hm]
      have := ringAt_add_card R e 0
      rw [zero_add] at this
      rw [this]
    rw [← per]
    have a : ∑ i ∈ range m, look D.B D.sp (g (0 + 1 + i)) = ∑ i ∈ range m, look D.B D.sp (T.nbr (T.ringAt v u (i + 1))).card := sum_congr rfl fun i _ => by rw [show 0 + 1 + i = i + 1 by omega]
    have b : ∑ i ∈ range m, look D.B D.co (k2 (g (0 + i)) (g (0 + i + 1))) = ∑ i ∈ range m, look D.B D.co (k2 (T.nbr (T.ringAt v u i)).card (T.nbr (T.turn (T.ringAt v u i) v)).card) :=
      sum_congr rfl fun i _ => by rw [zero_add, ← ringAt_succ]
    rw [a, b, zero_add]
    ring
end Lines.Count
end

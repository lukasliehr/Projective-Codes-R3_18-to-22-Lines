import Lines.Price

/-! # Stars that do not occur

The entries `key` of the dictionary of the search stand for stars (`Price.Fit`: the digits to the base 16 are the degree `d` of a vertex and the degrees of its neighbours in cyclic order, 0 = not
known). `bad tips cap low key`: a test of the kernel that no star of the triangulation fits to `key`, because of three facts:

* the degrees around a vertex of degree 3 are one of the triples `tips`, in any order;
* a vertex of degree `d` has at most `cap d` neighbours of degree 4;
* the four corners of two faces with a common edge have degrees with the sum at least `low`, if all of them are at least 4.

They are used at the vertex itself and at each of its neighbours, of which three consecutive neighbours are known. `NoStar`: no star fits. Such an entry may have any price: `DictP.join` puts a list of
entries with stars that do not occur behind a dictionary of prices. -/

noncomputable section
open Finset
namespace Lines
open Tammes Tammes.Hull27 Tammes.Hull27.Atlas
variable {N : ℕ} {T : Atlas N}

/-- the three facts -/
structure StarFacts (T : Atlas N) (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low : ℕ) : Prop where
  tip : ∀ z, (T.nbr z).card = 3 → ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ tips
  cap : ∀ v, ((T.nbr v).filter fun u => (T.nbr u).card = 4).card ≤ cap (T.nbr v).card
  two : ∀ {v a b c}, T.Tri v a b → T.Tri v b c → 4 ≤ (T.nbr v).card → 4 ≤ (T.nbr a).card → 4 ≤ (T.nbr b).card → 4 ≤ (T.nbr c).card →
    low ≤ (T.nbr v).card + (T.nbr a).card + (T.nbr b).card + (T.nbr c).card

/-- **no star fits to `key`** -/
def NoStar (T : Atlas N) (key : ℕ) : Prop := ∀ v u, T.edge v u → ¬ Price.Fit key (T.nbr v).card (T.word v u)

namespace Word
/-- the letter `a` is `p` or not known -/
def may (a p : ℕ) : Bool := a == 0 || a == p
/-- `a, b, c` in some order are one of the triples -/
def tipM (tips : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Bool := tips.any fun t =>
  (may a t.1 && (may b t.2.1 && may c t.2.2 || may b t.2.2 && may c t.2.1)) || (may a t.2.1 && (may b t.1 && may c t.2.2 || may b t.2.2 && may c t.1)) ||
    (may a t.2.2 && (may b t.1 && may c t.2.1 || may b t.2.1 && may c t.1))
/-- the letter number `j` of the star, cyclic -/
def letter (key d j : ℕ) : ℕ := key / 16 ^ (d - 1 - j % d) % 16
def one4 (a : ℕ) : ℕ := if a = 4 then 1 else 0
/-- the consecutive neighbours `a, e, b` around a vertex of degree `d`, seen from `e` -/
def winBad (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (d a e b : ℕ) : Bool :=
  if e = 0 then false else if e = 3 then !tipM tips d a b else decide (cap e < one4 d + one4 a + one4 b)
/-- the two faces between the consecutive neighbours `a, e, b` and the centre -/
def twoBad (low d a e b : ℕ) : Bool := Nat.ble 4 d && (Nat.ble 4 a && (Nat.ble 4 e && (Nat.ble 4 b && Nat.blt (d + a + e + b) low)))
def badW (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low key d : ℕ) : Bool :=
  (d == 3 && !tipM tips (letter key 3 0) (letter key 3 1) (letter key 3 2)) || decide (cap d < ((List.range d).filter fun j => letter key d j == 4).length) ||
    (List.range d).any fun j => winBad tips cap d (letter key d j) (letter key d (j + 1)) (letter key d (j + 2)) ||
      twoBad low d (letter key d j) (letter key d (j + 1)) (letter key d (j + 2))
/-- **the test** -/
def bad (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low key : ℕ) : Bool := (List.range 12).all fun d => !(key / 16 ^ d == d) || badW tips cap low key d

variable {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} {low : ℕ}

theorem may_of {a p : ℕ} (h : a = 0 ∨ a = p) : may a p = true := by simpa [may] using h

theorem tipM_of {a b c p q r : ℕ} (ha : a = 0 ∨ a = p) (hb : b = 0 ∨ b = q) (hc : c = 0 ∨ c = r) (h : ∃ t ∈ tips, ({p, q, r} : Multiset ℕ) = {t.1, t.2.1, t.2.2}) : tipM tips a b c = true := by
  obtain ⟨⟨x, y, z⟩, ht, e⟩ := h
  refine List.any_eq_true.mpr ⟨_, ht, ?_⟩
  have ha := may_of ha; have hb := may_of hb; have hc := may_of hc
  have pm : List.Perm [p, q, r] [x, y, z] := Multiset.coe_eq_coe.mp e
  have m : p = x ∧ (q = y ∧ r = z ∨ q = z ∧ r = y) ∨ p = y ∧ (q = x ∧ r = z ∨ q = z ∧ r = x) ∨ p = z ∧ (q = x ∧ r = y ∨ q = y ∧ r = x) := by
    have pt {l : List ℕ} {b c : ℕ} (h : List.Perm l [b, c]) {q r : ℕ} (e : l = [q, r]) : q = b ∧ r = c ∨ q = c ∧ r = b := by
      subst e
      have q1 : q ∈ [b, c] := h.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at q1
      rcases q1 with rfl | rfl
      · have := (List.perm_cons _).mp h; simp at this; exact .inl ⟨rfl, this⟩
      · have := (List.perm_cons _).mp (h.trans (List.Perm.swap _ _ _)); simp at this; exact .inr ⟨rfl, this⟩
    have p1 : p ∈ [x, y, z] := pm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at p1
    rcases p1 with rfl | rfl | rfl
    · exact .inl ⟨rfl, pt ((List.perm_cons _).mp pm) rfl⟩
    · exact .inr (.inl ⟨rfl, pt ((List.perm_cons _).mp (pm.trans (List.Perm.swap _ _ _))) rfl⟩)
    · refine .inr (.inr ⟨rfl, pt ((List.perm_cons p).mp (pm.trans ?_)) rfl⟩)
      exact ((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)
  show ((may a x && (may b y && may c z || may b z && may c y)) || (may a y && (may b x && may c z || may b z && may c x)) || (may a z && (may b x && may c y || may b y && may c x))) = true
  rcases m with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [ha, hb, hc]

/-- three different neighbours of a vertex of degree 3 -/
theorem tip3 (F : StarFacts T tips cap low) {z p q r : Fin N} (h3 : (T.nbr z).card = 3) (hp : p ∈ T.nbr z) (hq : q ∈ T.nbr z) (hr : r ∈ T.nbr z) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ∃ t ∈ tips, ({(T.nbr p).card, (T.nbr q).card, (T.nbr r).card} : Multiset ℕ) = {t.1, t.2.1, t.2.2} := by
  classical
  obtain ⟨A, B, C, ab, ac, bc, hn, ht⟩ := F.tip z h3
  refine ⟨_, ht, ?_⟩
  have e : ({p, q, r} : Finset (Fin N)) = {A, B, C} := by
    rw [← hn]
    refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hp, hq, hr]) ?_
    rw [h3, card_insert_of_notMem (by simp [pq, pr]), card_insert_of_notMem (by simp [qr]), card_singleton]
  have v1 : ({p, q, r} : Finset (Fin N)).val = {p, q, r} := by
    rw [insert_val_of_notMem (by simp [pq, pr]), insert_val_of_notMem (by simp [qr])]; rfl
  have v2 : ({A, B, C} : Finset (Fin N)).val = {A, B, C} := by
    rw [insert_val_of_notMem (by simp [ab, ac]), insert_val_of_notMem (by simp [bc])]; rfl
  have := congrArg (Multiset.map fun x => (T.nbr x).card) (v1.symm.trans ((congrArg Finset.val e).trans v2))
  simpa using this

theorem one4_le {a : ℕ} {x : Fin N} (h : a = 0 ∨ a = (T.nbr x).card) : one4 a ≤ if (T.nbr x).card = 4 then 1 else 0 := by
  unfold one4
  rcases h with rfl | rfl
  · simp
  · exact le_rfl

theorem win_ok (F : StarFacts T tips cap low) {x p q r : Fin N} {d a e b : ℕ} (he : e = 0 ∨ e = (T.nbr x).card) (hp : p ∈ T.nbr x) (hq : q ∈ T.nbr x) (hr : r ∈ T.nbr x) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r)
    (hd : d = (T.nbr p).card) (ha : a = 0 ∨ a = (T.nbr q).card) (hb : b = 0 ∨ b = (T.nbr r).card) : winBad tips cap d a e b = false := by
  classical
  unfold winBad
  rcases he with rfl | rfl
  · simp
  split_ifs with h0 h3
  · rfl
  · rw [tipM_of (.inr hd) ha hb (tip3 F h3 hp hq hr pq pr qr)]; rfl
  · rw [decide_eq_false_iff_not, not_lt]
    refine le_trans ?_ (F.cap x)
    rw [card_filter]
    have sub : ({p, q, r} : Finset (Fin N)) ⊆ T.nbr x := by simp [insert_subset_iff, hp, hq, hr]
    refine le_trans ?_ (sum_le_sum_of_subset sub)
    rw [sum_insert (by simp [pq, pr]), sum_insert (by simp [qr]), sum_singleton]
    have := one4_le (T := T) (.inr hd) (a := d); have := one4_le ha; have := one4_le hb
    omega

/-- the letters of a star that fits -/
theorem letter_ok (r : T.Regular) {key : ℕ} {v u : Fin N} (e : T.edge v u) (h : Price.Fit key (T.nbr v).card (T.word v u)) (j : ℕ) :
    letter key (T.nbr v).card j = 0 ∨ letter key (T.nbr v).card j = (T.nbr (T.ringAt v u j)).card := by
  have d3 := r.degree v
  have per : ∀ m k, T.ringAt v u (k + (T.nbr v).card * m) = T.ringAt v u k := by
    intro m; induction m with
    | zero => intro k; rfl
    | succ m ih => intro k; rw [Nat.mul_succ, ← Nat.add_assoc, ringAt_add_card r e, ih]
  have lt : j % (T.nbr v).card < (T.nbr v).card := Nat.mod_lt _ (by omega)
  have q := h.2 ((T.nbr v).card - 1 - j % (T.nbr v).card) (by omega)
  rw [show (T.nbr v).card - 1 - ((T.nbr v).card - 1 - j % (T.nbr v).card) = j % (T.nbr v).card by omega] at q
  refine q.imp id fun q => ?_
  show key / 16 ^ _ % 16 = _
  rw [q, List.getD_eq_getElem?_getD]
  unfold Atlas.word
  rw [List.getElem?_map, List.getElem?_range lt]
  show (T.nbr (T.ringAt v u (j % (T.nbr v).card))).card = _
  rw [← per (j / (T.nbr v).card) (j % (T.nbr v).card), Nat.mod_add_div]

/-- **The test is sound.** -/
theorem bad_ok (r : T.Regular) (F : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11) {key : ℕ} (h : bad tips cap low key = true) : NoStar T key := by
  classical
  intro v u e fit
  have d3 := r.degree v
  have h := List.all_eq_true.mp h (T.nbr v).card (List.mem_range.mpr (by have := deg v; omega))
  have top : (key / 16 ^ (T.nbr v).card == (T.nbr v).card) = true := beq_iff_eq.mpr fit.1
  rw [top] at h
  have L := letter_ok r e fit
  have inj := ringAt_injOn r e
  have ne {i j : ℕ} (hi : i < (T.nbr v).card) (hj : j < (T.nbr v).card) (ij : i ≠ j) : T.ringAt v u i ≠ T.ringAt v u j := fun q => ij (inj (by simpa using hi) (by simpa using hj) q)
  have mem (i : ℕ) : T.ringAt v u i ∈ T.nbr v := mem_nbr.mpr (ringAt_edge r e i)
  simp only [badW, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h3, h⟩ := h
    rw [h3] at L
    rw [tipM_of (L 0) (L 1) (L 2) (tip3 F h3 (mem 0) (mem 1) (mem 2) (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega)) (ne (by omega) (by omega) (by omega)))] at h
    exact absurd h (by simp)
  · refine absurd (F.cap v) (not_le.mpr (lt_of_lt_of_le (of_decide_eq_true h) ?_))
    have im : ((T.nbr v).filter fun x => (T.nbr x).card = 4).card = ((range (T.nbr v).card).filter fun j => (T.nbr (T.ringAt v u j)).card = 4).card := by
      conv_lhs => rw [← ringAt_image r e]
      rw [filter_image, card_image_of_injOn (inj.mono fun i hi => (mem_filter.mp hi).1)]
    rw [im]
    have : ((List.range (T.nbr v).card).filter fun j => letter key (T.nbr v).card j == 4).length = ((range (T.nbr v).card).filter fun j => letter key (T.nbr v).card j = 4).card := by
      rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      congr 1; ext j; simp
    rw [this]
    refine card_le_card fun j hj => ?_
    rw [mem_filter] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have := L j
    omega
  · obtain ⟨j, hj, h⟩ := List.any_eq_true.mp h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    swap
    · unfold twoBad at h
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
      obtain ⟨d4, a4, e4, b4, lt⟩ := h
      have tri (i : ℕ) : T.Tri v (T.ringAt v u (i + 1)) (T.ringAt v u i) := by
        rw [ringAt_succ]; exact (r.corner (r.rev (ringAt_edge r e i))).rot
      have a := (L j).resolve_left (by omega)
      have b := (L (j + 1)).resolve_left (by omega)
      have c := (L (j + 2)).resolve_left (by omega)
      have k := F.two (tri (j + 1)) (tri j) d4 (c ▸ b4) (b ▸ e4) (a ▸ a4)
      rw [show j + 1 + 1 = j + 2 from rfl] at k
      omega
    have ed (i : ℕ) : T.edge (T.ringAt v u (i + 1)) (T.ringAt v u i) := by
      rw [ringAt_succ]; exact (r.corner (r.rev (ringAt_edge r e i))).c.edge
    have two : T.ringAt v u j ≠ T.ringAt v u (j + 2) := by
      have hj := List.mem_range.mp hj
      by_cases l : j + 2 < (T.nbr v).card
      · exact ne hj l (by omega)
      · obtain ⟨k, hk⟩ : ∃ k, j + 2 = k + (T.nbr v).card := ⟨j + 2 - (T.nbr v).card, by omega⟩
        rw [hk, ringAt_add_card r e]
        exact ne hj (by omega) (by omega)
    rw [win_ok F (L (j + 1)) (mem_nbr.mpr (r.rev (ringAt_edge r e (j + 1)))) (mem_nbr.mpr (ed j)) (mem_nbr.mpr (r.rev (ed (j + 1)))) (fun q => ?_) (fun q => ?_) two rfl (L j) (L (j + 2))] at h
    · exact absurd h (by simp)
    · exact r.ne (ringAt_edge r e j) q
    · exact r.ne (ringAt_edge r e (j + 2)) q
end Word

/-! ## The dictionary of the search -/
namespace Price

/-- all entries of `F` are stars that do not occur -/
def badAll (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low F len : ℕ) : Bool := F >>> (64 * len) == 0 && (List.range len).all fun i => Word.bad tips cap low (F >>> (64 * i) % 2 ^ 40)

theorem noStar_zero (r : T.Regular) : NoStar T 0 := fun v u _ h => by
  have a := h.1; have b := r.degree v
  rw [Nat.zero_div] at a; omega

/-- **A dictionary of prices, with entries behind it whose stars do not occur** -/
theorem DictP.join {τ : Equiv.Perm (Fin N)} {dict B F len lenF : ℕ} {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} {low : ℕ} (r : T.Regular) (S : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11)
    (P : DictP τ T dict B) (hd : dict < 2 ^ (64 * len)) (hF : badAll tips cap low F lenF = true) : DictP τ T (dict + F * 2 ^ (64 * len)) B := by
  obtain ⟨s, s1, s2, s3⟩ := P
  refine ⟨s, s1, s2, fun v u e i fit => ?_⟩
  have e64 : (18446744073709551616 : ℕ) = 2 ^ 64 := by norm_num
  by_cases hi : i < len
  · have : ent (dict + F * 2 ^ (64 * len)) i = ent dict i := by
      show (dict + F * 2 ^ (64 * len)) >>> (64 * i) % 18446744073709551616 = dict >>> (64 * i) % 18446744073709551616
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, e64, show 2 ^ (64 * len) = 2 ^ (64 * (len - i - 1)) * 2 ^ 64 * 2 ^ (64 * i) by rw [← pow_add, ← pow_add]; congr 1; omega,
        ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]
    rw [this] at fit ⊢
    exact s3 v u e i fit
  · exfalso
    have : ent (dict + F * 2 ^ (64 * len)) i % 2 ^ 40 = F >>> (64 * (i - len)) % 2 ^ 40 := by
      show (dict + F * 2 ^ (64 * len)) >>> (64 * i) % 18446744073709551616 % 2 ^ 40 = _
      rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod, show 64 * i = 64 * len + 64 * (i - len) by omega, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ (64 * len),
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [this] at fit
    unfold badAll at hF
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hF
    by_cases hj : i - len < lenF
    · exact Word.bad_ok r S deg (hF.2 _ hj) v u e fit
    · rw [show 64 * (i - len) = 64 * lenF + 64 * (i - len - lenF) by omega, Nat.shiftRight_add, hF.1, Nat.zero_shiftRight, Nat.zero_mod] at fit
      exact noStar_zero r v u e fit

end Price
end Lines
end
#print axioms Lines.Word.bad_ok
#print axioms Lines.Price.DictP.join

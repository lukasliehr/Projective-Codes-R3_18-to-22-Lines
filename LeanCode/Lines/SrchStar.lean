import Lines.SrchFam

/-! # The order of the start stars

A line of degree `d` with every possible star is the root of the search. The start stars are ordered; below the star number `i` the stars with a smaller number are forbidden: a triangulation that has one of them is found below that star.
`Early Ws i T`: `T` has a star with a number less than `i`. `dict_early`: the dictionary may hold stars that never occur and the stars with a number less than `i`. `famOrd`: the result, if the root `i` is finished with the goal "`G` or `Early i`" for all `i`. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair Lines.Price
variable {N n : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}

/-- the word `W` is the star of a vertex -/
def Occ (T : Atlas N) (W : List ℕ) : Prop := ∃ v u, T.edge v u ∧ T.word v u = W
/-- a star with a number less than `i` occurs -/
def Early (Ws : List (List ℕ)) (i : ℕ) (T : Atlas N) : Prop := ∃ j < i, ∃ W, Ws[j]? = some W ∧ Occ T W
theorem Early.mono {Ws : List (List ℕ)} {i j : ℕ} (h : i ≤ j) : Early Ws i T → Early Ws j T := fun ⟨k, hk, x⟩ => ⟨k, hk.trans_le h, x⟩
theorem not_early_zero {Ws : List (List ℕ)} : ¬ Early Ws 0 T := fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)

/-- the word of a key of degree `d` -/
def wordOf (d key : ℕ) : List ℕ := (List.range d).map fun i => key / 16 ^ (d - 1 - i) % 16
/-- the key of a word -/
def enc (w : List ℕ) : ℕ := w.foldl (fun k d => 16 * k + d) w.length
/-- `w` is the star `W`, up to rotation and reflection -/
def same (W w : List ℕ) : Bool := (List.range W.length).any fun k => W.rotate k == w || W.reverse.rotate k == w
/-- `f` holds for all words that one gets if the letters 0 are replaced by letters of `ds` -/
def allW (ds : List ℕ) (f : List ℕ → Bool) : List ℕ → List ℕ → Bool
  | acc, [] => f acc
  | acc, a :: l => if a == 0 then ds.all fun d => allW ds f (acc ++ [d]) l else allW ds f (acc ++ [a]) l
/-- all rotations of the first `i` stars and of their reflections -/
def clos (Ws : List (List ℕ)) (i : ℕ) : List (List ℕ) := (Ws.take i).flatMap fun W => (List.range W.length).flatMap fun k => [W.rotate k, W.reverse.rotate k]
/-- every entry is a star that never occurs, or a star of degree `r`; then every star that fits is one of the first `i` stars or never occurs -/
def badE (tips : List (ℕ × ℕ × ℕ)) (cap : ℕ → ℕ) (low F len : ℕ) (r : ℕ) (ds : List ℕ) (Ws : List (List ℕ)) (i : ℕ) : Bool :=
  F >>> (64 * len) == 0 && (ds.all (· < 16) && ((Ws.take i).all (fun W => W.length == r && W.all (· < 16)) && Tammes.FaceK.force (bitsK (clos Ws i)) fun B => (List.range len).all fun e => Tammes.FaceK.force (F >>> (64 * e) % 2 ^ 40) fun key =>
    (key / 16 ^ r == r && allW ds (fun w => (B >>> val w) % 2 == 1 || Word.bad tips cap low (enc w)) [] (wordOf r key)) || Word.bad tips cap low key))
theorem clos_ok {Ws : List (List ℕ)} {i r : ℕ} (h : ∀ W ∈ Ws.take i, W.length = r ∧ ∀ a ∈ W, a < 16) {w : List ℕ} (hl : w.length = r) (hw : ∀ a ∈ w, a < 16) (b : (bitsK (clos Ws i) >>> val w) % 2 = 1) :
    ∃ W ∈ Ws.take i, same W w = true := by
  have : (bitsK (clos Ws i)).testBit (val w) = true := by rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, b]; rfl
  obtain ⟨w', m, e⟩ := bits_ok this
  obtain ⟨W, hW, m⟩ := List.mem_flatMap.mp m
  obtain ⟨k, hk, m⟩ := List.mem_flatMap.mp m
  obtain ⟨l, a⟩ := h W hW
  have q : w'.length = r ∧ ∀ a ∈ w', a < 16 := by
    rcases List.mem_pair.mp m with rfl | rfl
    · exact ⟨by rw [List.length_rotate, l], fun x hx => a x (List.mem_rotate.mp hx)⟩
    · exact ⟨by rw [List.length_rotate, List.length_reverse, l], fun x hx => a x (List.mem_reverse.mp (List.mem_rotate.mp hx))⟩
  have e : w' = w := val_inj q.2 hw (q.1.trans hl.symm) e
  subst e
  refine ⟨W, hW, List.any_eq_true.mpr ⟨k, hk, ?_⟩⟩
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  exact (List.mem_pair.mp m).imp Eq.symm Eq.symm

theorem word_length (v u : Fin N) : (T.word v u).length = (T.nbr v).card := by unfold Atlas.word; rw [List.length_map, List.length_range]
theorem occ_rot (r : T.Regular) {W : List ℕ} {v u : Fin N} (e : T.edge v u) {k : ℕ} (hk : k < W.length) (h : W.rotate k = T.word v u) : Occ T W := by
  refine ⟨v, T.ringAt v u (W.length - k), ringAt_edge r e _, ?_⟩
  rw [Tammes.Gen.word_rotate r e, ← h, List.rotate_rotate, show k + (W.length - k) = W.length by omega, List.rotate_length]
theorem occ_flip (E : Quo T τ) {W : List ℕ} (h : Occ T W.reverse) : Occ T W := by
  obtain ⟨v, u, e, h⟩ := h
  obtain ⟨u', hu'⟩ : ∃ u', T.edge v u' ∧ T.turn u' v = u := by
    obtain ⟨x, hx⟩ := E.reg.pre e
    exact ⟨x, E.reg.rev hx.edge, hx.next⟩
  have wa := word_anti E hu'.1
  rw [hu'.2, h, List.reverse_reverse] at wa
  exact ⟨τ v, τ u', E.map.edge hu'.1, wa⟩
theorem same_ok (E : Quo T τ) {W : List ℕ} {v u : Fin N} (e : T.edge v u) (h : same W (T.word v u) = true) : Occ T W := by
  unfold same at h
  simp only [List.mem_range, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨k, hk, h | h⟩ := h
  · exact occ_rot E.reg e hk h
  · exact occ_flip E (occ_rot E.reg e (by rwa [List.length_reverse]) h)
theorem allW_ok {ds : List ℕ} {f : List ℕ → Bool} : ∀ {l l' acc : List ℕ}, List.Forall₂ (fun a b => (a = 0 ∨ a = b) ∧ b ∈ ds) l l' → allW ds f acc l = true → f (acc ++ l') = true
  | _, _, acc, .nil, h => by rw [List.append_nil]; exact h
  | _, _, acc, .cons (a := a) (b := b) (l₁ := l) (l₂ := l') p q, h => by
    unfold allW at h
    rw [show acc ++ b :: l' = (acc ++ [b]) ++ l' by simp]
    split_ifs at h with z
    · exact allW_ok q (List.all_eq_true.mp h b p.2)
    · have := p.1.resolve_left (by simpa using z)
      subst this
      exact allW_ok q h
theorem deg_unique {a b K : ℕ} (ha : K / 16 ^ a = a) (hb : K / 16 ^ b = b) : a = b := by
  have key : ∀ {a b K : ℕ}, a < b → K / 16 ^ a = a → K / 16 ^ b = b → False := by
    intro a b K ab ha hb
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt ab
    rw [show a + c + 1 = a + (c + 1) by ring, pow_add, ← Nat.div_div_eq_div_mul, ha] at hb
    have := Nat.div_le_self a (16 ^ (c + 1))
    omega
  rcases lt_trichotomy a b with l | l | l
  · exact (key l ha hb).elim
  · exact l
  · exact (key l hb ha).elim
theorem foldl_enc : ∀ (w : List ℕ) (c : ℕ), w.foldl (fun k d => 16 * k + d) c = Nat.ofDigits 16 (w.reverse ++ [c]) := fun w => by
  induction w using List.reverseRecOn with
  | nil => intro c; simp
  | append_singleton w d ih => intro c; rw [List.foldl_append, ih]; simp [Nat.ofDigits_cons]; ring
theorem enc_fit {w : List ℕ} (h : ∀ a ∈ w, a < 16) (hl : w.length < 16) : Price.Fit (enc w) w.length w := by
  have all : ∀ a ∈ w.reverse ++ [w.length], a < 16 := by
    intro a ha
    rcases List.mem_append.mp ha with m | m
    · exact h a (List.mem_reverse.mp m)
    · rw [List.mem_singleton.mp m]; exact hl
  have q : ∀ i, enc w / 16 ^ i = Nat.ofDigits 16 ((w.reverse ++ [w.length]).drop i) := fun i => by
    unfold enc; rw [foldl_enc]; exact Nat.ofDigits_div_pow_eq_ofDigits_drop i (by norm_num) _ all
  refine ⟨?_, fun i hi => Or.inr ?_⟩
  · rw [q, List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp)]; simp
  · rw [q, List.drop_eq_getElem_cons (by simp; omega), Nat.ofDigits_cons]
    have b := all _ (List.getElem_mem (l := w.reverse ++ [w.length]) (n := i) (by simp; omega))
    rw [Nat.add_mul_mod_self_left]
    rw [Nat.mod_eq_of_lt b, List.getElem_append_left (by simpa using hi), List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]

/-- **The dictionary below the star number `i`** -/
theorem dict_early (E : Quo T τ) {F lenF low i r : ℕ} {ds : List ℕ} {tips : List (ℕ × ℕ × ℕ)} {cap : ℕ → ℕ} {Ws : List (List ℕ)} (S : StarFacts T tips cap low) (deg : ∀ v, (T.nbr v).card ≤ 11) (hds : ∀ v, (T.nbr v).card ∈ ds)
    (hF : badE tips cap low F lenF r ds Ws i = true) (no : ¬ Early Ws i T) : DictP τ T F 0 := by
  unfold badE at hF
  simp only [forceB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hF
  obtain ⟨hF1, hd, hW, hF⟩ := hF
  refine ⟨fun _ => 0, fun _ => rfl, by simp, fun v u e k fit => ?_⟩
  exfalso
  have : Price.ent F k % 2 ^ 40 = F >>> (64 * k) % 2 ^ 40 := by
    show F >>> (64 * k) % 18446744073709551616 % 2 ^ 40 = _
    rw [show (18446744073709551616 : ℕ) = 2 ^ 40 * 2 ^ 24 by norm_num, Nat.mod_mul_right_mod]
  rw [this] at fit
  by_cases hk : k < lenF
  · rcases (hF k hk).symm with b | ⟨h1, b⟩
    · exact Word.bad_ok E.reg S deg b v u e fit
    · have d3 := E.reg.degree v
      have L := deg_unique h1 fit.1
      have wl := word_length (T := T) v u
      have wd : ∀ a ∈ T.word v u, a ∈ ds := fun a ha => by
        unfold Atlas.word at ha
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
        exact hds _
      have := allW_ok (l' := T.word v u) (List.forall₂_iff_get.mpr ⟨by rw [wl, wordOf, List.length_map, List.length_range, L], fun j a b => ⟨?_, wd _ (List.get_mem _ _)⟩⟩) b
      · rw [List.nil_append, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with s | s
        · obtain ⟨W, hW, s⟩ := clos_ok hW (by rw [wl, L]) (fun a ha => hd a (wd a ha)) s
          obtain ⟨j, hj, hW⟩ := List.mem_iff_getElem.mp hW
          rw [List.length_take] at hj
          rw [List.getElem_take] at hW
          exact no ⟨j, by omega, W, by rw [List.getElem?_eq_getElem (by omega), hW], same_ok E e s⟩
        · refine Word.bad_ok E.reg S deg s v u e ?_
          have := enc_fit (w := T.word v u) (fun a ha => ?_) (by rw [wl]; have := deg v; omega)
          · rwa [wl] at this
          · unfold Atlas.word at ha
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
            exact (deg _).trans_lt (by norm_num)
      · have hj : j < (T.nbr v).card := by rw [wl] at b; exact b
        have := fit.2 ((T.nbr v).card - 1 - j) (by omega)
        rw [show (T.nbr v).card - 1 - ((T.nbr v).card - 1 - j) = j by omega, List.getD_eq_getElem _ _ b] at this
        simp only [List.get_eq_getElem, wordOf, List.getElem_map, List.getElem_range, L]; exact this
  · rw [show 64 * k = 64 * lenF + 64 * (k - lenF) by omega, Nat.shiftRight_add, hF1, Nat.zero_shiftRight, Nat.zero_mod] at fit
    exact noStar_zero E.reg v u e fit

variable [NeZero N] {h : N = n + n}
omit [NeZero N] in
theorem Fd.of {G : Prop} {D : ℕ} (g : G) (A : Ag) : Fd h T D G A := fun _ => g
omit [NeZero N] in
theorem Fd.imp {G G' : Prop} {D : ℕ} (g : G → G') {A : Ag} (f : Fd h T D G A) : Fd h T D G' A := fun r => g (f r)
/-- **All start stars, in this order** -/
theorem famOrd {C : Cls} {M len Z0 G0 d : ℕ} {G : Prop} {Wl : List (List ℕ)} (x : Ctx h T C (fun _ => 0) M len Z0 G0 G) (hv : ∃ v, (T.nbr v).card = d) (d0 : 0 < d) (full : ∀ W ∈ Wl, W.all (· != 0) = true) (e : startWords C.D C.ds Wl d Z0 G0 = true)
    (w : ∀ (i : ℕ) (W : List ℕ), Wl[i]? = some W → Fd h T C.D (G ∨ Early Wl i T) (root C.D Z0 G0 W)) : G := by
  classical
  have ex : ∃ i : ℕ, ∃ W, Wl[i]? = some W ∧ Occ T W := by
    obtain ⟨W, hW, v, u, ed, f1, f2⟩ := every_ok x.env x.start hv (startWords_ok d0 e)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hW
    refine ⟨i, _, List.getElem?_eq_getElem hi, v, u, ed, ?_⟩
    refine List.ext_getElem (by rw [word_length, f1]) fun j a b => ?_
    have z := List.all_eq_true.mp (full _ hW) _ (List.getElem_mem b)
    have := (f2 j b).resolve_left (by rw [List.getD_eq_getElem _ _ b]; simpa using z)
    rw [List.getD_eq_getElem _ _ b] at this
    rw [this]; simp only [Atlas.word, List.getElem_map, List.getElem_range]
  obtain ⟨W, hW, v, u, ed, o⟩ := Nat.find_spec ex
  have f : FitW T v u W := ⟨by rw [← o, word_length], fun j hj => Or.inr (by subst o; rw [List.getD_eq_getElem _ _ hj]; simp only [Atlas.word, List.getElem_map, List.getElem_range])⟩
  rcases w _ W hW (root_ok x.env x.start ed f) with g | ⟨j, hj, W', a, b⟩
  · exact g
  · exact (Nat.find_min ex hj ⟨W', a, b⟩).elim
end Lines.Gen
end
#print axioms Lines.Gen.dict_early
#print axioms Lines.Gen.famOrd

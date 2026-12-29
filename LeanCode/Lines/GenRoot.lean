import Lines.GenStep
import Tammes.GenFlip

/-! # The start of the search

`root_ok`: the star of a vertex with the word `W` is a part of the triangulation. `every_ok`: a list `Ws` of words that contains one word of every class of words up to rotation and reflection is
enough: the reflection is the star of the antipode. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s Z0 G0 : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d p q m : ℕ} {w v u : Fin N} {C : Cls} {A r : Ag}

/-- the start values: no vertex has a known neighbour, and `j` vertices of degree `d` more than there are do not exist -/
structure Start (T : Atlas N) (D Z0 G0 : ℕ) : Prop where
  rooms : ∀ j ≤ 18, ∀ y < 64, Z0.testBit (64 * j + y) = decide (D < j)
  low : ∀ q < 384, G0.testBit q = false
  num : ∀ d, 1 ≤ d → ∀ j < 32, G0.testBit (384 + 32 * d + j) = true → (univ.filter fun v => (T.nbr v).card = d).card < 2 * j

/-- the vertices of the labels: `2 ↦ v`, `4 + 2 i ↦` neighbour number `i` -/
def base (T : Atlas N) (v u : Fin N) : ℕ → Fin N
  | 0 => v
  | 1 => v
  | i + 2 => T.ringAt v u i
def lbl (T : Atlas N) (τ : Equiv.Perm (Fin N)) (v u : Fin N) (x : ℕ) : Fin N := if x % 2 = 0 then base T v u (x / 2) else τ (base T v u (x / 2))

/-- the agenda is one state that belongs to `φ` and has the labels `2 … 2 d + 3` -/
def At (T : Atlas N) (τ : Equiv.Perm (Fin N)) (D : ℕ) (cost : Fin N → ℕ) (n d : ℕ) (φ : ℕ → Fin N) (A : Ag) : Prop :=
  ∃ K H Z G s, A = Ag.cons K H Z G s Ag.nil ∧ Real T τ D cost n K H Z G s φ ∧ ∀ x, 2 ≤ x → x < 2 * d + 4 → Lb G x

theorem At.ra (h : At T τ D cost n d φ A) : RA (Rl T τ D cost n) A := by
  obtain ⟨K, H, Z, G, s, rfl, R, -⟩ := h; exact Or.inl ⟨φ, R⟩

theorem Quo.no_fix (E : Quo T τ) (x : Fin N) : x ≠ τ x := fun k => by
  obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (E.reg.degree x))
  have hu := mem_nbr.mp hu
  exact E.both hu (by have := E.map.edge hu; rwa [← k] at this)

theorem lbl_anti (E : Quo T τ) : lbl T τ v u (anti x) = τ (lbl T τ v u x) := by
  unfold lbl; rw [anti_eq]
  split_ifs with h1 h2 h2
  · omega
  · rw [show (x + 1) / 2 = x / 2 by omega]
  · rw [show (x - 1) / 2 = x / 2 by omega, E.inv]
  · omega

theorem lbl_inj (E : Quo T τ) (e : T.edge v u) (hx : 2 ≤ x) (hx' : x < 2 * (T.nbr v).card + 4) (hy : 2 ≤ y) (hy' : y < 2 * (T.nbr v).card + 4) (h : lbl T τ v u x = lbl T τ v u y) : x = y := by
  have r := E.reg
  -- the points are in different pairs
  have key : ∀ i j, 1 ≤ i → i < (T.nbr v).card + 2 → 1 ≤ j → j < (T.nbr v).card + 2 → (base T v u i = base T v u j → i = j) ∧ base T v u i ≠ τ (base T v u j) := by
    intro i j i1 i2 j1 j2
    match i, j with
    | 1, 1 => exact ⟨fun _ => rfl, E.no_fix _⟩
    | 1, j + 2 =>
      have f := ringAt_edge r e j
      exact ⟨fun h => absurd h (r.ne f), fun h => E.loop v (by have h : v = τ (T.ringAt v u j) := h; rw [h, E.inv, ← h]; exact f)⟩
    | i + 2, 1 =>
      have f := ringAt_edge r e i
      exact ⟨fun h => absurd h.symm (r.ne f), fun h => E.loop v (by have h : T.ringAt v u i = τ v := h; rwa [h] at f)⟩
    | i + 2, j + 2 =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ringAt_injOn r e (mem_coe.mpr (mem_range.mpr (by omega : i < _))) (mem_coe.mpr (mem_range.mpr (by omega : j < _))) h
        omega
      · have h : T.ringAt v u i = τ (T.ringAt v u j) := h
        exact E.both (ringAt_edge r e j) (h ▸ ringAt_edge r e i)
  have k := key (x / 2) (y / 2) (by omega) (by omega) (by omega) (by omega)
  have k' := key (y / 2) (x / 2) (by omega) (by omega) (by omega) (by omega)
  unfold lbl at h
  split_ifs at h with h1 h2 h2
  · have := k.1 h; omega
  · exact absurd h k.2
  · exact absurd h.symm k'.2
  · have := k.1 (τ.injective h); omega

theorem th_zero : th 0 x y = 0 := fld_zero
theorem tf_zero : tf 0 x y = 0 := by unfold tf; rw [th_zero]; simp

theorem start_ok (E : Env T τ C cost n) (S : Start T C.D Z0 G0) (e : T.edge v u) (hd : (T.nbr v).card = d) : At T τ C.D cost n d (lbl T τ v u) (start d Z0 G0) := by
  have d9 : d ≤ 9 := by have := E.hD v; have := E.D9; omega
  subst hd
  set d := (T.nbr v).card with hd
  set G := G0 ||| ((1 <<< (2 * d + 4)) - 4) <<< 256 with hG
  have lb : ∀ q, (((1 <<< (2 * d + 4)) - 4) <<< 256).testBit q = decide (258 ≤ q ∧ q < 2 * d + 260) := fun q => by
    have e4 : (1 <<< (2 * d + 4)) - 4 = (2 ^ (2 * d + 2) - 1) <<< 2 := by
      rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.sub_mul, ← pow_add]
    rw [e4, ← Nat.shiftLeft_add, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
    apply decide_eq_decide.mpr; omega
  have gb : ∀ q, G.testBit q = (G0.testBit q || decide (258 ≤ q ∧ q < 2 * d + 260)) := fun q => by rw [hG, Nat.testBit_or, lb]
  have L : ∀ x, Lb G x ↔ 2 ≤ x ∧ x < 2 * d + 4 := fun x => by
    unfold Lb
    by_cases h : x < 64
    · rw [gb, S.low _ (by omega), Bool.false_or, decide_eq_true_eq]; omega
    · constructor
      · exact fun k => absurd k.1 h
      · intro k; omega
  have dz : ∀ y < 64, dig G y = 0 := fun y hy => by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit]
    by_cases h : i < 4
    · rw [dig_fld, fld_bit h, gb, S.low _ (by omega), decide_eq_false (by omega)]; rfl
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le dig_lt (show 2 ^ 4 ≤ 2 ^ i from Nat.pow_le_pow_right (by norm_num) (by omega)))
  have an : ∀ x, 2 ≤ x ∧ x < 2 * d + 4 → 2 ≤ anti x ∧ anti x < 2 * d + 4 := fun x h => by rw [anti_eq]; split_ifs <;> omega
  -- the labels are different vertices, so `d` is smaller than `n`
  have dn : 2 * d + 4 ≤ 2 * n + 2 := by
    have := card_le_card_of_injOn (s := Ico 2 (2 * d + 4)) (t := (univ : Finset (Fin N))) (lbl T τ v u) (fun _ _ => by simp) fun x hx y hy h => by
      have hx := mem_Ico.mp (mem_coe.mp hx); have hy := mem_Ico.mp (mem_coe.mp hy)
      exact lbl_inj E.q e hx.1 hx.2 hy.1 hy.2 h
    rw [Nat.card_Ico, card_univ, Fintype.card_fin] at this
    have := E.N2; omega
  refine ⟨0, 0, Z0, G, 0, ?_, ⟨⟨fun x h => ⟨((L x).mp h).1, h.1⟩, fun x y hx hy h => ?_, fun x h => ?_, fun x y h => absurd tf_zero h, fun x y h => absurd tf_zero h, fun x y h => absurd tf_zero h,
    fun x y h => absurd tf_zero h⟩, fun x h => by have := (L x).mp h; omega, fun x hx y hy => ?_, fun j hj y hy => ?_, fun x hx h => absurd (dz x hx) h, fun x hx => by rw [dz x hx, dz _ (anti_lt hx)],
    fun e he j hj h => ?_, fun x hx => ?_, by simp⟩, fun x h1 h2 => (L x).mpr ⟨h1, h2⟩⟩
  · unfold start; simp only [lor_eq, shl_eq, nmul, nadd, nsub]; rfl
  · have hx := (L x).mp hx; have hy := (L y).mp hy
    exact lbl_inj E.q e hx.1 hx.2 hy.1 hy.2 h
  · exact ⟨(L _).mpr (an x ((L x).mp h)), lbl_anti E.q⟩
  · rw [tf_zero]; unfold cv cv2; simp
  · rw [S.rooms j hj y hy, decide_eq_true_eq]
    have g0 : gn 0 y = 0 := by unfold gn ks; rw [card_eq_zero]; exact filter_eq_empty_iff.mpr fun z _ h => by unfold kn at h; rw [tf_zero, tf_zero] at h; simp at h
    unfold fd; rw [if_pos (dz y hy), g0, Nat.add_zero]
  · rw [gb, decide_eq_false (by omega), Bool.or_false] at h
    exact lt_of_lt_of_le (S.num e he j hj h) (Nat.le_add_right _ _)
  · have := anti_lt hx
    rw [gb, gb, S.low _ (by omega), S.low _ (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]

theorem setG_lab (hd : d ≤ 9) (h : Lb G y) : Lb (setG G x d) y := ⟨h.1, by rw [setG_bit hd (by omega), h.2]; rfl⟩

theorem setA_ok (E : Env T τ C cost n) (h : At T τ C.D cost n d φ A) (x2 : 2 ≤ x) (xd : x < 2 * d + 4) (hp : p = 0 ∨ p = (T.nbr (φ x)).card) : At T τ C.D cost n d φ (setA C.D x p A) := by
  obtain ⟨K, H, Z, G, s, rfl, R, L⟩ := h
  unfold setA; rw [sel_eq]
  split_ifs with h0
  · exact ⟨K, H, Z, G, s, rfl, R, L⟩
  · have hp := hp.resolve_left fun h => h0 (beq_iff.mpr h)
    show At _ _ _ _ _ _ _ (Bool.rec _ _ _)
    rw [sel_eq]
    split_ifs with h1
    · have h1 := beq_iff.mp h1
      rw [split1_ok' E R (L x x2 xd) h1 hp.symm]
      exact ⟨K, H, _, _, s, rfl, R.set E.q E.D9 E.hD (L x x2 xd) h1 hp.symm, fun y h2 h3 => setG_lab (by have := E.hD (φ x); have := E.D9; omega) (L y h2 h3)⟩
    · exact ⟨K, H, Z, G, s, rfl, R, L⟩

theorem sets_ok (E : Env T τ C cost n) : ∀ (W : List ℕ) (x : ℕ) (A : Ag), At T τ C.D cost n d φ A → 2 ≤ x → x + 2 * W.length ≤ 2 * d + 4 →
    (∀ i < W.length, W.getD i 0 = 0 ∨ W.getD i 0 = (T.nbr (φ (x + 2 * i))).card) → At T τ C.D cost n d φ (sets C.D W x A)
  | [], _, _, h, _, _, _ => h
  | p :: W, x, A, h, x2, hl, hW => by
    show At _ _ _ _ _ _ _ (sets C.D W (x + 2) (setA C.D x p A))
    rw [List.length_cons] at hl hW
    refine sets_ok E W (x + 2) _ (setA_ok E h x2 (by omega) (by simpa using hW 0 (by omega))) (by omega) (by omega) fun i hi => ?_
    have := hW (i + 1) (by omega)
    rwa [List.getD_cons_succ, show x + 2 * (i + 1) = x + 2 + 2 * i by ring] at this

theorem addC_ok (E : Env T τ C cost n) (h : At T τ C.D cost n d φ A) (ha : 2 ≤ a ∧ a < 2 * d + 4) (hb : 2 ≤ b ∧ b < 2 * d + 4) (hc : 2 ≤ c ∧ c < 2 * d + 4) (e : T.edge (φ a) (φ b))
    (tn : T.turn (φ a) (φ b) = φ c) : At T τ C.D cost n d φ (addC a b c A) := by
  obtain ⟨K, H, Z, G, s, rfl, R, L⟩ := h
  have la := L a ha.1 ha.2
  have lb := L b hb.1 hb.2
  have lc := L c hc.1 hc.2
  show At _ _ _ _ _ _ _ (Bool.rec _ _ _)
  rw [sel_eq]
  split_ifs with h
  · have h0 : tf H a b = 0 := by
      have h := bit_eq_zero.mp (beq_iff.mp h)
      by_contra k; have h' := (R.cv_iff la.1 lb.1).mpr k
      have h : K.testBit (64 * a + b) = false := h
      rw [h] at h'; simp at h'
    have fl : ∀ {x y}, Lb G x → Lb G y → Nat.xor 1 (bit (around K x) y) = if kn H x y then 0 else 1 := fun hx hy => by
      rw [flag_val]; simp only [R.around_bit hx.1 hy.1]
    exact ⟨_, _, _, _, _, rfl, R.add E.q E.D9 E.hD la lb lc h0 e tn (fl la lb) (fl lb lc) (fl lc la), L⟩
  · exact ⟨K, H, Z, G, s, rfl, R, L⟩

theorem fan_ok (E : Env T τ C cost n) (e : T.edge v u) (hd : (T.nbr v).card = d) : ∀ (m i : ℕ) (A : Ag), At T τ C.D cost n d (lbl T τ v u) A → m + i + 1 = d → At T τ C.D cost n d (lbl T τ v u) (fan m (4 + 2 * i) A) := by
  have r := E.q.reg
  have l2 : lbl T τ v u 2 = v := rfl
  have l4 : ∀ i, lbl T τ v u (4 + 2 * i) = T.ringAt v u i := fun i => by
    unfold lbl; rw [if_pos (by omega), show (4 + 2 * i) / 2 = i + 2 by omega]; rfl
  have tr : ∀ i, T.turn v (T.ringAt v u (i + 1)) = T.ringAt v u i := fun i => by
    rw [ringAt_succ]; exact (r.corner (r.rev (ringAt_edge r e i))).b.next
  intro m
  induction m with
  | zero =>
    intro i A h hi
    show At _ _ _ _ _ _ _ (addC 2 4 (4 + 2 * i) A)
    refine addC_ok E h ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [l2, l4 0]; exact e) ?_
    rw [l2, l4 0, l4 i]
    have := tr i
    rwa [show i + 1 = 0 + (T.nbr v).card by omega, ringAt_add_card r e] at this
  | succ m ih =>
    intro i A h hi
    show At _ _ _ _ _ _ _ (fan m (4 + 2 * i + 2) (addC 2 (4 + 2 * i + 2) (4 + 2 * i) A))
    rw [show 4 + 2 * i + 2 = 4 + 2 * (i + 1) by ring]
    refine ih (i + 1) _ (addC_ok E h ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [l2, l4]; exact ringAt_edge r e _) ?_) (by omega)
    rw [l2, l4, l4]; exact tr i

/-- `W` is the word of `v` from `u` on; the letter 0 stands for every degree -/
def FitW (T : Atlas N) (v u : Fin N) (W : List ℕ) : Prop := W.length = (T.nbr v).card ∧ ∀ i < W.length, W.getD i 0 = 0 ∨ W.getD i 0 = (T.nbr (T.ringAt v u i)).card

theorem lbl_ring (i : ℕ) : lbl T τ v u (4 + 2 * i) = T.ringAt v u i := by
  unfold lbl; rw [if_pos (by omega), show (4 + 2 * i) / 2 = i + 2 by omega]; rfl

/-- **The star of `v` is the first state.** -/
theorem root_ok (E : Env T τ C cost n) (S : Start T C.D Z0 G0) (e : T.edge v u) {W : List ℕ} (f : FitW T v u W) : RA (Rl T τ C.D cost n) (root C.D Z0 G0 W) := by
  have d3 := E.q.reg.degree v
  obtain ⟨f1, f2⟩ := f
  have h1 : At T τ C.D cost n W.length (lbl T τ v u) (start W.length Z0 G0) := start_ok E S e f1.symm
  have h2 := setA_ok E (x := 2) (p := W.length) h1 le_rfl (by omega) (Or.inr f1)
  have h3 := sets_ok E W 4 _ h2 (by omega) (by omega) (fun i hi => by rw [lbl_ring]; exact f2 i hi)
  have h4 := fan_ok E e f1.symm (W.length - 1) 0 _ h3 (by omega)
  exact At.ra h4

/-! ## All words -/

/-- the value of a word -/
def val (w : List ℕ) : ℕ := w.foldl (fun k d => 16 * k + d) 0
/-- the word is in the list, or a rotation of it or of its reflection is smaller -/
def leaf (Ws : List (List ℕ)) (w : List ℕ) : Bool := Ws.contains w || (List.range w.length).any fun i => Nat.blt (val (w.rotate i)) (val w) || Nat.blt (val (w.reverse.rotate i)) (val w)
/-- all words with `n` more letters -/
def every (D : ℕ) (ds : List ℕ) (Ws : List (List ℕ)) : ℕ → ℕ → Ag → List ℕ → Bool
  | 0, _, A, w => isNil A || leaf Ws w
  | n + 1, x, A, w => isNil A || ds.all fun d => every D ds Ws n (x + 2) (setA D x d A) (w ++ [d])

theorem every_leaf (E : Env T τ C cost n) {Ws : List (List ℕ)} {f : ℕ → ℕ} : ∀ (m x : ℕ) (A : Ag) (w : List ℕ), At T τ C.D cost n d φ A → 2 ≤ x → x + 2 * m ≤ 2 * d + 4 →
    (∀ i < m, f i = (T.nbr (φ (x + 2 * i))).card) → every C.D C.ds Ws m x A w = true → leaf Ws (w ++ (List.range m).map f) = true
  | 0, _, A, w, h, _, _, _, e => by
    obtain ⟨K, H, Z, G, s, rfl, -⟩ := h
    simpa [every, isNil] using e
  | m + 1, x, A, w, h, x2, hx, hf, e => by
    have h' := h
    obtain ⟨K, H, Z, G, s, rfl, -⟩ := h
    have e : (C.ds.all fun d => every C.D C.ds Ws m (x + 2) (setA C.D x d (Ag.cons K H Z G s Ag.nil)) (w ++ [d])) = true := by simpa [every, isNil] using e
    have f0 := hf 0 (by omega)
    have := List.all_eq_true.mp e (f 0) (by rw [f0]; exact E.deg _)
    have := every_leaf E m (x + 2) _ (w ++ [f 0]) (f := fun i => f (i + 1)) (setA_ok E h' x2 (by omega) (Or.inr (by rw [f0]; rfl))) (by omega) (by omega)
      (fun i hi => by rw [hf (i + 1) (by omega), show x + 2 * (i + 1) = x + 2 + 2 * i by ring]) this
    rwa [List.append_assoc, show [f 0] ++ (List.range m).map (fun i => f (i + 1)) = (List.range (m + 1)).map f by rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl] at this

/-- the star of the antipode has the reflected word -/
theorem word_anti (E : Quo T τ) (e : T.edge v u) : T.word (τ v) (τ u) = (T.word v (T.turn u v)).reverse := by
  have r := E.reg
  rw [← Tammes.Gen.word_flip r.pure r e]
  unfold Atlas.word
  have c : ∀ x, (T.nbr (τ x)).card = (T.nbr x).card := fun x => E.map.degree E.inv x
  have at_ : ∀ i, T.ringAt (τ v) (τ u) i = τ ((Tammes.Gen.flip T).ringAt v u i) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      have r' := Tammes.Gen.flip_regular r r.pure
      have e' : T.edge v ((Tammes.Gen.flip T).ringAt v u i) := ringAt_edge (T := Tammes.Gen.flip T) r' e i
      rw [ringAt_succ, ringAt_succ, ih, E.map.turn e']; rfl
  rw [c]
  exact List.map_congr_left fun i _ => by rw [at_, c]; rfl

theorem every_ok (E : Env T τ C cost n) (S : Start T C.D Z0 G0) {Ws : List (List ℕ)} (hv : ∃ v, (T.nbr v).card = d) (h : every C.D C.ds Ws d 4 (setA C.D 2 d (start d Z0 G0)) [] = true) :
    ∃ W ∈ Ws, ∃ v u, T.edge v u ∧ FitW T v u W := by
  have r := E.q.reg
  let P : ℕ → Prop := fun k => ∃ v u, T.edge v u ∧ (T.nbr v).card = d ∧ val (T.word v u) = k
  have ex : ∃ k, P k := by
    obtain ⟨v, hv⟩ := hv
    obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (r.degree v))
    exact ⟨_, v, u, mem_nbr.mp hu, hv, rfl⟩
  obtain ⟨v, u, e, hd, hk⟩ := Nat.find_spec ex
  have least : ∀ v' u', T.edge v' u' → (T.nbr v').card = d → ¬ val (T.word v' u') < val (T.word v u) := fun v' u' e' hd' hl => Nat.find_min ex (hk ▸ hl) ⟨v', u', e', hd', rfl⟩
  have l4 : ∀ i, lbl T τ v u (4 + 2 * i) = T.ringAt v u i := lbl_ring
  have l := every_leaf E (Ws := Ws) (f := fun i => (T.nbr (T.ringAt v u i)).card) d 4 _ [] (setA_ok E (x := 2) (p := d) (start_ok E S e hd) le_rfl (by have := r.degree v; omega) (Or.inr hd.symm)) (by omega) (by omega)
    (fun i _ => by rw [l4]) h
  rw [List.nil_append] at l
  have ew : (List.range d).map (fun i => (T.nbr (T.ringAt v u i)).card) = T.word v u := by unfold Atlas.word; rw [hd]
  rw [ew] at l
  have len : (T.word v u).length = d := by unfold Atlas.word; simp [hd]
  rcases Bool.or_eq_true _ _ ▸ l with l | l
  · refine ⟨T.word v u, by simpa using l, v, u, e, by rw [len, hd], fun i hi => Or.inr ?_⟩
    rw [len] at hi
    unfold Atlas.word
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  · exfalso
    obtain ⟨i, -, l⟩ := List.any_eq_true.mp l
    rcases Bool.or_eq_true _ _ ▸ l with l | l
    · rw [← Tammes.Gen.word_rotate r e] at l
      exact least _ _ (ringAt_edge r e i) hd (Nat.blt_eq.mp l)
    · -- the reflection is a word of the antipode
      obtain ⟨u', hu'⟩ : ∃ u', T.edge v u' ∧ T.turn u' v = u := by
        obtain ⟨x, hx⟩ := r.pre e
        exact ⟨x, r.rev hx.edge, hx.next⟩
      have e2 := E.q.map.edge hu'.1
      have wa := word_anti E.q hu'.1
      rw [hu'.2] at wa
      rw [← wa, ← Tammes.Gen.word_rotate r e2] at l
      exact least _ _ (ringAt_edge r e2 i) (by rw [E.q.map.degree E.q.inv]; exact hd) (Nat.blt_eq.mp l)

end Lines.Gen

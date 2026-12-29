import Lines.GenRoot
import Lines.GenEndK
import Lines.CertPairAut
import Tammes.GenShow

/-! # The complete states are in the list

`isMap_ok`: a complete state that passes the comparison is the triangulation `full h (triQ N n F)`, with a numbering that commutes with the antipodes. `unit_ok`: soundness of a unit, whose
end states are complete states or states of other units. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
open Tammes.CertK (fin)
variable {N n : ℕ} {T : Atlas N} {D K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {x y z k R F M e E len full₀ : ℕ} {C : Cls}

theorem fc {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem and2_iff' {a b : Bool} : Tammes.FaceK.and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [Tammes.FaceK.and2]

/-- **A list of triangles with different darts, as many as `T` has, shows `T`.** -/
theorem shows_list (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) {l : List (Triple N)} {σ : Equiv.Perm (Fin N)} (nd : (Tammes.Gen.dartsOf l).Nodup) (len : 3 * l.length + 12 = 6 * N)
    (tr : ∀ f ∈ l, T.Tri (σ f.1) (σ f.2.1) (σ f.2.2)) : Shows T σ l := by
  refine ⟨tr, ?_⟩
  have ln : (Tammes.Gen.dartsOf l).length = 3 * l.length := by simp [Tammes.Gen.dartsOf, List.length_flatMap, Function.comp_def, Nat.mul_comm]
  let E : Finset (Fin N × Fin N) := univ.filter fun e => T.edge e.1 e.2
  have cE : E.card + 12 = 6 * N := by
    rw [← deg]
    congr 1
    have : E = (univ.sigma fun x => T.nbr x).map ⟨fun e => (e.1, e.2), fun a b h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
      ext e; constructor
      · intro h; exact mem_map.mpr ⟨⟨e.1, e.2⟩, mem_sigma.mpr ⟨mem_univ _, mem_nbr.mpr (mem_filter.mp h).2⟩, rfl⟩
      · intro h; obtain ⟨d, hd, rfl⟩ := mem_map.mp h; exact mem_filter.mpr ⟨mem_univ _, mem_nbr.mp (mem_sigma.mp hd).2⟩
    rw [this, card_map, card_sigma]
  let D := (Tammes.Gen.dartsOf l).toFinset.map (σ.prodCongr σ).toEmbedding
  have cD : D.card = 3 * l.length := by rw [card_map, List.toFinset_card_of_nodup nd, ln]
  have sub : D ⊆ E := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_map.mp he
    obtain ⟨f, hf, hd⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hd)
    have t := tr f hf
    simp only [E, mem_filter, mem_univ, true_and]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    exacts [t.a.edge, t.b.edge, t.c.edge]
  have eq : D = E := eq_of_subset_of_card_le sub (by omega)
  intro x u e
  have mem : (x, u) ∈ D := by rw [eq]; simp [E, e]
  obtain ⟨d, hd, he⟩ := mem_map.mp mem
  have : d = (σ.symm x, σ.symm u) := by
    have h1 : σ d.1 = x := congrArg Prod.fst he
    have h2 : σ d.2 = u := congrArg Prod.snd he
    rw [← h1, ← h2]; simp
  rw [← this]
  exact List.count_eq_one_of_mem nd (List.mem_toFinset.mp hd)

theorem distinct_ok : ∀ {l : List ℕ} {M : ℕ}, distinct M l = true → l.Nodup ∧ ∀ c ∈ l, M.testBit c = false
  | [], _, _ => by simp
  | c :: l, M, h => by
    obtain ⟨h1, h2⟩ := and2_iff'.mp h
    obtain ⟨nd, h3⟩ := distinct_ok h2
    have h1 : M.testBit c = false := bit_eq_zero.mp (beq_iff.mp h1)
    have h4 : ∀ x ∈ l, M.testBit x = false ∧ x ≠ c := fun x hx => by
      have h : (M ||| 1 <<< c).testBit x = false := h3 x hx
      rw [Nat.testBit_or, bit_one, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; exact h
    refine ⟨List.nodup_cons.mpr ⟨fun hc => (h4 c hc).2 rfl, nd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [h1, (h4 x hx).1]

/-- the numbers `64 x + y` of the darts -/
def dcode (l : List (Triple N)) : List ℕ := (Tammes.Gen.dartsOf l).map fun d => 64 * d.1.val + d.2.val
theorem dcode_ok (n32 : N ≤ 64) {l : List (Triple N)} (h : distinct 0 (dcode l) = true) : (Tammes.Gen.dartsOf l).Nodup := List.Nodup.of_map _ (distinct_ok h).1

/-! ## The labels of the points -/

theorem lb_fld : lb R x = fld 6 R x := rfl
theorem lb_lt : lb R x < 64 := fld_lt (m := 6)
theorem ones_bit (n : ℕ) : ∀ i, (((1 <<< (6 * n)) - 1) / 63).testBit i = decide (i % 6 = 0 ∧ i < 6 * n) := by
  have e : ((1 <<< (6 * n)) - 1) / 63 = ∑ k ∈ range n, 64 ^ k := by
    rw [Nat.one_shiftLeft, pow_mul, show 2 ^ 6 = 64 by norm_num]
    exact (Nat.geomSum_eq (by norm_num) n).symm
  rw [e]
  clear e
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    have lt : ∑ k ∈ range n, 64 ^ k < 2 ^ (6 * n) := by
      rw [pow_mul, show 2 ^ 6 = 64 by norm_num, Nat.geomSum_eq (by norm_num) n]
      have : 0 < 64 ^ n := by positivity
      omega
    rw [sum_range_succ, show (64 : ℕ) ^ n = 2 ^ (6 * n) * 1 by rw [pow_mul]; norm_num, Nat.add_comm, Nat.testBit_two_pow_mul_add _ lt, ih]
    split_ifs with h
    · apply decide_eq_decide.mpr; omega
    · rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
      apply decide_eq_decide.mpr; omega

/-- the points `k` and `k + n` have antipodal labels -/
theorem lbs_anti {r : ℕ} (hr : r < 2 ^ (6 * n)) (hk : k < n) : lb (lbs n r) (k + n) = anti (lb (lbs n r) k) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 6
  · have big : ∀ j, 6 * n ≤ j → r.testBit j = false := fun j hj => Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hj))
    have b1 : ∀ j, (lbs n r).testBit j = (r.testBit j || (decide (6 * n ≤ j) && (r.testBit (j - 6 * n) ^^ decide ((j - 6 * n) % 6 = 0 ∧ j - 6 * n < 6 * n)))) := fun j => by
      unfold lbs
      have o := ones_bit n (j - 6 * n)
      simp only [lor_eq, shl_eq, xor_eq, nmul, nsub, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_xor]
      rw [show Nat.div (1 <<< (6 * n) - 1) 63 = (1 <<< (6 * n) - 1) / 63 from rfl, o]
    rw [lb_fld, fld_bit hi, b1, big _ (by rw [Nat.mul_add]; omega), Bool.false_or, decide_eq_true (by rw [Nat.mul_add]; omega), Bool.true_and,
      show 6 * (k + n) + i - 6 * n = 6 * k + i by rw [Nat.mul_add]; omega]
    unfold anti
    rw [xor_eq, Nat.testBit_xor, lb_fld, fld_bit hi, b1, decide_eq_false (by omega : ¬ 6 * n ≤ 6 * k + i), Bool.false_and, Bool.or_false]
    congr 1
    rw [show (1 : ℕ) = 2 ^ 1 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    apply decide_eq_decide.mpr; omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le lb_lt (show 2 ^ 6 ≤ 2 ^ i from Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (anti_lt lb_lt) (show 2 ^ 6 ≤ 2 ^ i from Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem cover_bit : ∀ k, (cover R k).testBit x = true ↔ ∃ i < k, lb R i = x
  | 0 => by show (0 : ℕ).testBit x = true ↔ _; simp
  | k + 1 => by
    show (cover R k ||| 1 <<< lb R k).testBit x = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, cover_bit k, bit_one, decide_eq_true_eq]
    constructor
    · rintro (⟨i, h1, h2⟩ | h)
      exacts [⟨i, by omega, h2⟩, ⟨k, by omega, h.symm⟩]
    · rintro ⟨i, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | rfl
      exacts [Or.inl ⟨i, h, h2⟩, Or.inr h2.symm]

theorem faces_ok : ∀ {k F : ℕ}, faces H R N k F = true → ∀ t ∈ decQ k F, face0 H R N t.1 t.2.1 t.2.2 = true
  | 0, _, _, _, h => absurd h (by simp [decQ])
  | k + 1, F, h, t, ht => by
    obtain ⟨h1, h2⟩ := and2_iff'.mp h
    rcases List.mem_cons.mp ht with rfl | ht
    exacts [h1, faces_ok h2 t ht]

variable [NeZero N] (h : N = n + n)

/-- **A complete state of the list** -/
theorem isMap_ok (q : Quo T (tau h)) (n31 : n ≤ 31) (hf : full₀ = (2 ^ (2 * n) - 1) <<< 2) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (R₀ : Real T (tau h) D cost n K H Z G s φ)
    (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true) (ok : isMap n full₀ M len e H G = true) :
    ∃ m < len, ∃ σ, Comm h σ ∧ Shows T σ (full h (triQ N n (mapF n M m))) := by
  unfold isMap at ok
  simp only [and2_iff', fc] at ok
  obtain ⟨g1, g2, g3, g4⟩ := ok
  have n1 : 1 ≤ n := by have := NeZero.ne N; omega
  set r := Nat.mod (Nat.shiftRight e 12) (Nat.pow 2 (Nat.mul 6 n)) with hr
  have rl : r < 2 ^ (6 * n) := Nat.mod_lt _ (Nat.two_pow_pos (6 * n))
  set R := lbs n r with hR
  have g1 := beq_iff.mp g1
  have g3 := beq_iff.mp g3
  have m0 : Nat.mod e 4096 < len := Nat.blt_eq.mp g2
  set m := Nat.mod e 4096
  have fb : ∀ x, full₀.testBit x = decide (2 ≤ x ∧ x < 2 * n + 2) := fun x => by
    rw [hf, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, ← Bool.decide_and]
    apply decide_eq_decide.mpr; omega
  have L : ∀ x, 2 ≤ x → x < 2 * n + 2 → Lb G x := fun x h1 h2 => lab_bit.mp (by rw [g1, fb]; simp [h1, h2])
  have cov : ∀ x, 2 ≤ x → x < 2 * n + 2 → ∃ i < 2 * n, lb R i = x := fun x h1 h2 => (cover_bit _).mp (by rw [show 2 * n = Nat.mul 2 n from rfl, g3, fb]; simp [h1, h2])
  have rg : ∀ i < 2 * n, 2 ≤ lb R i ∧ lb R i < 2 * n + 2 := fun i hi => by
    have := (cover_bit (R := R) (2 * n)).mpr ⟨i, hi, rfl⟩
    rw [show 2 * n = Nat.mul 2 n from rfl, g3, fb, decide_eq_true_eq] at this; exact this
  have sur : Function.Surjective fun k : Fin N => φ (lb R k.1) := fun w => by
    obtain ⟨z, hz, e⟩ := R₀.onto (by omega) L w
    obtain ⟨i, hi, e'⟩ := cov z (R₀.part.lt z hz).1 (R₀.top z hz)
    exact ⟨⟨i, by omega⟩, by show φ (lb R i) = w; rw [e', e]⟩
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective _ (Finite.surjective_iff_bijective.mp sur)
  have σv : ∀ k : Fin N, σ k = φ (lb R k.1) := fun _ => rfl
  have cm : Comm h σ := fun k => by
    have kN := k.2
    rw [σv, σv]
    have lk := L _ (rg k.1 (by omega)).1 (rg k.1 (by omega)).2
    rw [← (R₀.part.anti _ lk).2, tau_val]
    split_ifs with hk
    · rw [lbs_anti rl hk]
    · have := lbs_anti (n := n) (k := k.1 - n) rl (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      rw [← hR] at this; rw [this, anti_anti]
  refine ⟨m, m0, σ, cm, ?_⟩
  have tr : ∀ f ∈ triQ N n (mapF n M m), T.Tri (σ f.1) (σ f.2.1) (σ f.2.2) := fun f hf => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    have f0 := faces_ok g4 t ht
    unfold face0 at f0
    simp only [and2_iff'] at f0
    obtain ⟨x2, y2, z2, f0⟩ := f0
    have x2 : t.1 < 2 * n := Nat.blt_eq.mp x2
    have y2 : t.2.1 < 2 * n := Nat.blt_eq.mp y2
    have z2 : t.2.2 < 2 * n := Nat.blt_eq.mp z2
    have fv : ∀ {x}, x < 2 * n → ((fin N x : Fin N) : ℕ) = x := fun hx => Nat.mod_eq_of_lt (by omega)
    show T.Tri (σ (fin N t.1)) (σ (fin N t.2.1)) (σ (fin N t.2.2))
    rw [σv, σv, σv, fv x2, fv y2, fv z2]
    have e1 : th H (lb R t.1) (lb R t.2.1) = lb R t.2.2 := by
      rw [← beq_iff.mp f0]
      unfold th fld
      simp only [land_eq, shr_eq, nmul, nadd]
      rw [show 8 * (64 * lb R t.2.1 + lb R t.1) = 512 * lb R t.2.1 + 8 * lb R t.1 by ring, show 2 ^ 8 - 1 = 255 by norm_num]
    have e2 : tf H (lb R t.1) (lb R t.2.1) = lb R t.2.2 := by rw [tf_eq lb_lt lb_lt, e1]
    have ne : tf H (lb R t.1) (lb R t.2.1) ≠ 0 := by rw [e2]; have := (rg _ z2).1; omega
    obtain ⟨p, q'⟩ := R₀.part.edge _ _ ne
    rw [e2] at q'
    have := q.reg.corner p
    rwa [q'] at this
  refine shows_list deg (dcode_ok (by omega) (good m m0)) ?_ fun f hf => ?_
  · have ln : (triQ N n (mapF n M m)).length = 2 * n - 2 := by unfold triQ; rw [List.length_map, decQ_len]
    unfold full; rw [List.length_append, List.length_map, ln]; omega
  · rcases List.mem_append.mp hf with hf | hf
    · exact tr f hf
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      have t := q.map.tri q.inv q.reg (tr g hg)
      show T.Tri (σ (tau h g.2.1)) (σ (tau h g.1)) (σ (tau h g.2.2))
      rw [cm, cm, cm]; exact t

/-! ## Units -/

/-- the state of the unit is not a part of the triangulation, unless `Goal` -/
def Dead (T : Atlas N) (τ : Equiv.Perm (Fin N)) (D : ℕ) (cost : Fin N → ℕ) (n : ℕ) (Goal : Prop) (A : Ag) : Prop := RA (Rl T τ D cost n) A → Goal

theorem anyCut_ok {cs : List Cut} : ∀ {i : ℕ}, anyCut cs K H Z G s i = true → ∃ c ∈ cs, cutA c = Ag.cons K H Z G s Ag.nil := by
  induction cs with
  | nil => intro i h; exact absurd h (by simp [anyCut])
  | cons c cs ih =>
    intro i h
    have h : (Bool.rec (motive := fun _ => Bool) (anyCut cs K H Z G s (Nat.pred i)) (isCut c K H Z G s) (Nat.beq i 0) : Bool) = true := h
    rw [sel_eq] at h
    split_ifs at h
    · unfold isCut at h
      simp only [and2_iff', beq_iff] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨c, by simp, rfl⟩
    · obtain ⟨c, h1, h2⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ h1, h2⟩

/-- **Soundness of a unit** -/
theorem unit_ok (V : Env T (tau h) C cost n) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    {Goal : Prop} (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) {cs : List Cut} {L : List ℕ} {A : Ag}
    (u : unit C (okE n C.full M len E cs) L A = true) (dead : ∀ c ∈ cs, Dead T (tau h) C.D cost n Goal (cutA c)) : Dead T (tau h) C.D cost n Goal A := by
  refine search_ok V (fun i K H Z G s φ ok R => ?_) u
  unfold okE at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · obtain ⟨m, hm, σ, h1, h2⟩ := isMap_ok h V.q V.n31 V.full deg R good ok
    exact goal m hm σ h1 h2
  · obtain ⟨c, hc, e⟩ := anyCut_ok ok
    exact dead c hc (by rw [e]; exact Or.inl ⟨φ, R⟩)

end Lines.Gen
#print axioms Lines.Gen.unit_ok

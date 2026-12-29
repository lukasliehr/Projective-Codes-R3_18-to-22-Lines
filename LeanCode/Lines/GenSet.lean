import Lines.GenSt

/-! # A new label, a new degree, a new price -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
variable {D n K H Z G s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {a b c x y z d t1 t2 t3 p q m : ℕ} {w v : Fin N} {C : Cls}

theorem dig_fld : dig G x = fld 4 G x := rfl
theorem dig_lt : dig G x < 16 := fld_lt (m := 4)
theorem dig_congr {G' : ℕ} (hx : x < 64) (h : ∀ i < 256, G'.testBit i = G.testBit i) : dig G' x = dig G x := fld_congr fun i hi => h _ (by omega)

/-- the two bits at `p + x`, `p + x'` -/
theorem two_bit (hx : x < 64) (hp : p % 2 = 0) : (3 <<< (p + (x &&& 62))).testBit q = true ↔ ∃ y, pr x y ∧ q = p + y := by
  rw [bit_three, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact ⟨x &&& 62, (pr_iff hx).mp (Or.inl rfl), h⟩
    · exact ⟨(x &&& 62) + 1, (pr_iff hx).mp (Or.inr rfl), by omega⟩
  · rintro ⟨y, h, e⟩
    rcases (pr_iff hx).mpr h with h | h <;> omega

theorem setG_bit (hd : d ≤ 9) (hq : 256 ≤ q) : (setG G x d).testBit q = (G.testBit q || decide (384 + 32 * d ≤ q ∧ q ≤ 414 + 32 * d) && G.testBit (q + 1)) := by
  have low : (17 * d) <<< (4 * (x &&& 62)) < 2 ^ q := by
    have h62 : x &&& 62 ≤ 62 := Nat.and_le_right
    rw [Nat.shiftLeft_eq]
    calc 17 * d * 2 ^ (4 * (x &&& 62)) < 2 ^ 8 * 2 ^ (4 * 62) := by
          refine Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 256 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  have M : ∀ i, (4294967294 : ℕ).testBit i = decide (1 ≤ i ∧ i ≤ 31) := fun i => by
    by_cases h : i < 32
    · interval_cases i <;> rfl
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 4294967294 < 2 ^ 32) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      symm; rw [decide_eq_false_iff_not]; omega
  unfold setG
  simp only [lor_eq, land_eq, shl_eq, shr_eq, nmul, nadd, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow low, Bool.false_or]
  rw [Nat.testBit_shiftLeft, M, Nat.add_comm 1 q, Bool.and_comm (G.testBit (q + 1)), ← Bool.decide_and]
  congr 2
  apply decide_eq_decide.mpr; omega

theorem setG_dig (hx : x < 64) (hd : d ≤ 9) (hy : y < 64) (h0 : pr x y → dig G y = 0) : dig (setG G x d) y = if pr x y then d else dig G y := by
  have hi : fld 4 ((G &&& 4294967294 <<< (384 + 32 * d)) >>> 1) y = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    by_cases h : i < 4
    · rw [fld_bit h, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]
      simp; intro _ h; omega
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le fld_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  have e : (17 * d) <<< (4 * (x &&& 62)) = d <<< (4 * (x &&& 62)) ||| d <<< (4 * ((x &&& 62) + 1)) := by
    have : 17 * d = d ||| d <<< 4 := by interval_cases d <;> rfl
    rw [this, Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add]; congr 2; ring
  unfold setG
  simp only [lor_eq, land_eq, shl_eq, shr_eq, nmul, nadd]
  rw [dig_fld, fld_or, fld_or, hi, e, fld_or, fld_shl (by omega), fld_shl (by omega), Nat.or_zero]
  have k := pr_iff (y := y) hx
  by_cases h : pr x y
  · rw [if_pos h]
    have h0 := h0 h
    rw [dig_fld] at h0
    rw [h0, Nat.zero_or]
    rcases k.mpr h with e | e
    · rw [if_pos e, if_neg (by omega), Nat.or_zero]
    · rw [if_neg (by omega), if_pos e, Nat.zero_or]
  · rw [if_neg h, if_neg (fun e => h (k.mp (Or.inl e))), if_neg (fun e => h (k.mp (Or.inr e)))]
    simp [dig_fld]

theorem pr_lt (hx : x < 64) (h : pr x y) : y < 64 := by rcases h with rfl | rfl; exacts [hx, anti_lt hx]
theorem pr_anti : pr x (anti y) ↔ pr x y := by unfold pr; rw [anti_inj, ← anti_eq_iff, or_comm, anti_eq_iff]

namespace Real
variable (R : Real T τ D cost n K H Z G s φ)
include R

theorem dig_deg (h : Lb G x) (h0 : dig G x ≠ 0) : (T.nbr (φ x)).card = dig G x := (R.dg x h.1 h0).2
theorem deg_le (hD : ∀ v, (T.nbr v).card ≤ D) (h : Lb G x) : (T.nbr (φ x)).card ≤ fd D G x := by
  unfold fd; split_ifs with k
  · exact hD _
  · exact (R.dig_deg h k).le
theorem lab_anti (hx : x < 64) : Lb G (anti x) ↔ Lb G x := by
  refine ⟨fun h => ?_, fun h => (R.part.anti x h).1⟩
  have := (R.part.anti _ h).1; rwa [anti_anti] at this

/-- a label with one more neighbour has room -/
theorem room (r : T.Regular) (hD : ∀ v, (T.nbr v).card ≤ D) (h : Lb G x) (e : T.edge (φ x) w) (new : ∀ z, kn H x z → φ z ≠ w) : Z.testBit (64 + x) = false := by
  by_contra k
  rw [Bool.not_eq_false] at k
  have := (R.rooms 1 (by omega) x h.1).mp (by rw [Nat.mul_one]; exact k)
  have := R.gn_lt r e new
  have := R.deg_le hD h
  omega
theorem room2 (r : T.Regular) (hD : ∀ v, (T.nbr v).card ≤ D) (h : Lb G x) (e : T.edge (φ x) w) (f : T.edge (φ x) v) (ne : w ≠ v) (new : ∀ z, kn H x z → φ z ≠ w ∧ φ z ≠ v) :
    Z.testBit (128 + x) = false := by
  by_contra k
  rw [Bool.not_eq_false] at k
  have := (R.rooms 2 (by omega) x h.1).mp k
  have := R.gn_lt2 r e f ne new
  have := R.deg_le hD h
  omega

/-- **A new label** -/
theorem new (E : Quo T τ) (n31 : n ≤ 31) (hc : c < 64) (c2 : 2 ≤ c) (cn : c < 2 * n + 2) (nl : ¬ Lb G c) (hw : ∀ z, Lb G z → φ z ≠ w) :
    ∃ φ', Real T τ D cost n K H Z (G ||| 3 <<< (256 + (c &&& 62))) s φ' ∧ (∀ z, Lb G z → φ' z = φ z) ∧ φ' (c &&& 62) = w ∧ Lb (G ||| 3 <<< (256 + (c &&& 62))) (c &&& 62) ∧
      ∀ z, Lb G z → Lb (G ||| 3 <<< (256 + (c &&& 62))) z := by
  set G' := G ||| 3 <<< (256 + (c &&& 62)) with hG'
  set e := c &&& 62 with he
  have pe : pr c e := (pr_iff hc).mp (Or.inl rfl)
  have e6 : e < 64 := pr_lt hc pe
  have bit_ : ∀ q, G'.testBit q = true ↔ G.testBit q = true ∨ ∃ y, pr c y ∧ q = 256 + y := fun q => by
    rw [hG', Nat.testBit_or, Bool.or_eq_true, he, two_bit hc (by norm_num)]
  have old : ∀ q, (q < 256 ∨ 320 ≤ q) → G'.testBit q = G.testBit q := fun q hq => by
    rw [Bool.eq_iff_iff, bit_]
    constructor
    · rintro (h | ⟨y, h, e⟩)
      · exact h
      · have := pr_lt hc h; omega
    · exact Or.inl
  have pp : ∀ y, pr c y ↔ y = e ∨ y = anti e := fun y => by
    rcases pe with h | h <;> rw [h]
    · exact Iff.rfl
    · rw [anti_anti]; exact or_comm
  have lb : ∀ y, Lb G' y ↔ Lb G y ∨ y = e ∨ y = anti e := fun y => by
    unfold Lb; rw [bit_, ← pp]
    constructor
    · rintro ⟨h1, h | ⟨z, h, e⟩⟩
      · exact Or.inl ⟨h1, h⟩
      · have : y = z := by omega
        exact Or.inr (this ▸ h)
    · rintro (h | h)
      · exact ⟨h.1, Or.inl h.2⟩
      · exact ⟨pr_lt hc h, Or.inr ⟨y, h, rfl⟩⟩
  have ne' : ¬ Lb G e := fun h => nl (by
    rcases pe with k | k
    · rwa [k] at h
    · rw [k] at h; exact (R.lab_anti hc).mp h)
  have na' : ¬ Lb G (anti e) := fun h => ne' ((R.lab_anti e6).mp h)
  have ean : anti e ≠ e := anti_ne
  let φ' : ℕ → Fin N := fun x => if x = e then w else if x = anti e then τ w else φ x
  have f1 : φ' e = w := if_pos rfl
  have f2 : φ' (anti e) = τ w := by show (if anti e = e then w else if anti e = anti e then τ w else φ (anti e)) = τ w; rw [if_neg ean, if_pos rfl]
  have f3 : ∀ z, Lb G z → φ' z = φ z := fun z h => by
    show (if z = e then w else if z = anti e then τ w else φ z) = φ z
    rw [if_neg (fun k : z = e => ne' (k ▸ h)), if_neg (fun k : z = anti e => na' (k ▸ h))]
  have hw' : ∀ z, Lb G z → φ z ≠ τ w := fun z h k => hw _ (R.part.anti z h).1 (by rw [(R.part.anti z h).2, k, E.inv])
  have ww : w ≠ τ w := fun k => by
    obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (E.reg.degree w))
    have hu := mem_nbr.mp hu
    exact E.both hu (by have := E.map.edge hu; rwa [← k] at this)
  have lt : e < 2 * n + 2 ∧ 2 ≤ e ∧ anti e < 2 * n + 2 ∧ 2 ≤ anti e := by
    have h1 : e = 2 * (c / 2) := land62 hc
    have h2 := anti_eq (x := e)
    split_ifs at h2 <;> omega
  have dg' : ∀ x < 64, dig G' x = dig G x := fun x hx => dig_congr hx fun i hi => old i (Or.inl hi)
  have P := R.part
  refine ⟨φ', ⟨⟨fun x h => ?_, fun x y hx hy k => ?_, fun x h => ?_, fun x y h => ?_, fun x y h => ?_, P.rot, P.sym⟩, fun x h => ?_, R.kv, ?_, fun x hx h => ?_, fun x hx => ?_,
    fun d hd j hj h => ?_, fun x hx => ?_, ?_⟩, f3, f1, (lb e).mpr (Or.inr (Or.inl rfl)), fun z h => (lb z).mpr (Or.inl h)⟩
  · rcases (lb x).mp h with h | rfl | rfl
    · exact P.lt x h
    · omega
    · have := anti_lt e6; omega
  · rcases (lb x).mp hx with hx | rfl | rfl <;> rcases (lb y).mp hy with hy | rfl | rfl
    · rw [f3 _ hx, f3 _ hy] at k; exact P.inj _ _ hx hy k
    · rw [f3 _ hx, f1] at k; exact absurd k (hw _ hx)
    · rw [f3 _ hx, f2] at k; exact absurd k (hw' _ hx)
    · rw [f3 _ hy, f1] at k; exact absurd k.symm (hw _ hy)
    · rfl
    · rw [f1, f2] at k; exact absurd k ww
    · rw [f3 _ hy, f2] at k; exact absurd k.symm (hw' _ hy)
    · rw [f1, f2] at k; exact absurd k.symm ww
    · rfl
  · rcases (lb x).mp h with h | rfl | rfl
    · obtain ⟨h1, h2⟩ := P.anti x h
      exact ⟨(lb _).mpr (Or.inl h1), by rw [f3 _ h1, f3 _ h, h2]⟩
    · exact ⟨(lb _).mpr (Or.inr (Or.inr rfl)), by rw [f2, f1]⟩
    · rw [anti_anti]; exact ⟨(lb _).mpr (Or.inr (Or.inl rfl)), by rw [f2, f1, E.inv]⟩
  · obtain ⟨h1, h2, h3⟩ := P.dom x y h; exact ⟨(lb _).mpr (Or.inl h1), (lb _).mpr (Or.inl h2), (lb _).mpr (Or.inl h3)⟩
  · obtain ⟨h1, h2, h3⟩ := P.dom x y h
    rw [f3 _ h1, f3 _ h2, f3 _ h3]; exact P.edge x y h
  · rcases (lb x).mp h with h | rfl | rfl
    exacts [R.top x h, lt.1, lt.2.2.1]
  · intro j hj y hy; rw [R.rooms j hj y hy]; unfold fd; rw [dg' y hy]
  · rw [dg' x hx] at h ⊢
    obtain ⟨h1, h2⟩ := R.dg x hx h
    exact ⟨(lb _).mpr (Or.inl h1), by rw [f3 _ h1]; exact h2⟩
  · rw [dg' x hx, dg' _ (anti_lt hx)]; exact R.dga x hx
  · rw [old _ (Or.inr (by omega))] at h
    have := R.num d hd j hj h
    rwa [filter_congr (q := fun x => dig G x = d) fun x hx => by rw [dg' x (mem_range.mp hx)]]
  · rw [old _ (Or.inr (by omega)), old _ (Or.inr (by omega))]; exact R.pm x hx
  · refine R.paid.trans ?_
    rw [sum_congr rfl fun x hx => by rw [← f3 x (mem_filter.mp hx).2.1]]
    refine sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨h1, (lb _).mpr (Or.inl h2), by rw [old _ (Or.inr (by omega))]; exact h3⟩

/-- a pair of vertices of degree `d` is left -/
theorem left (E : Quo T τ) (hx : Lb G x) (h0 : dig G x = 0) (hd : (T.nbr (φ x)).card = d) :
    ((range 64).filter fun y => dig G y = d).card + 2 ≤ (univ.filter fun v => (T.nbr v).card = d).card := by
  have d3 : 3 ≤ d := hd ▸ E.reg.degree _
  have x6 := hx.1
  have h0' : dig G (anti x) = 0 := by rw [R.dga x x6]; exact h0
  have hx' := (R.part.anti x hx).1
  have dx' : (T.nbr (φ (anti x))).card = d := by rw [(R.part.anti x hx).2, E.map.degree E.inv]; exact hd
  have n1 : anti x ∉ (range 64).filter fun y => dig G y = d := fun h => by have := (mem_filter.mp h).2; omega
  have n2 : x ∉ insert (anti x) ((range 64).filter fun y => dig G y = d) := fun h => by
    rcases mem_insert.mp h with h | h
    · exact anti_ne h.symm
    · have := (mem_filter.mp h).2; omega
  have lb : ∀ y ∈ insert x (insert (anti x) ((range 64).filter fun y => dig G y = d)), Lb G y ∧ (T.nbr (φ y)).card = d := fun y hy => by
    simp only [mem_insert, mem_filter, mem_range] at hy
    rcases hy with rfl | rfl | ⟨h1, h2⟩
    · exact ⟨hx, hd⟩
    · exact ⟨hx', dx'⟩
    · obtain ⟨h3, h4⟩ := R.dg y h1 (by omega); exact ⟨h3, h4.trans h2⟩
  have := card_le_card_of_injOn (s := insert x (insert (anti x) ((range 64).filter fun y => dig G y = d))) (t := univ.filter fun v => (T.nbr v).card = d) φ
    (fun y hy => by simpa using (lb y hy).2) fun y hy z hz e => R.part.inj _ _ (lb y hy).1 (lb z hz).1 e
  rwa [card_insert_of_notMem n2, card_insert_of_notMem n1] at this

/-- **A new degree** -/
theorem set (E : Quo T τ) (D9 : D ≤ 9) (hD : ∀ v, (T.nbr v).card ≤ D) (hx : Lb G x) (h0 : dig G x = 0) (hd : (T.nbr (φ x)).card = d) :
    Real T τ D cost n K H (dec Z x (D - d)) (setG G x d) s φ := by
  have d3 : 3 ≤ d := hd ▸ E.reg.degree _
  have dD : d ≤ D := hd ▸ hD _
  have x6 := hx.1
  have h0' : dig G (anti x) = 0 := by rw [R.dga x x6]; exact h0
  have dg' : ∀ y < 64, dig (setG G x d) y = if pr x y then d else dig G y := fun y hy =>
    setG_dig x6 (by omega) hy fun h => by rcases h with rfl | rfl; exacts [h0, h0']
  have lb : ∀ y, Lb (setG G x d) y ↔ Lb G y := fun y => by
    unfold Lb
    refine and_congr_right fun hy => ?_
    rw [setG_bit (by omega) (by omega), decide_eq_false (by omega)]; simp
  have lb' : Lb (setG G x d) = Lb G := funext fun y => propext (lb y)
  have pd : ∀ y < 64, (setG G x d).testBit (320 + y) = G.testBit (320 + y) := fun y hy => by
    rw [setG_bit (by omega) (by omega), decide_eq_false (by omega)]; simp
  have hx' := (R.part.anti x hx).1
  have dx' : (T.nbr (φ (anti x))).card = d := by rw [(R.part.anti x hx).2, E.map.degree E.inv]; exact hd
  have f9 : ∀ y < 64, fd D G y ≤ 9 := fun y hy => by
    unfold fd; split_ifs with h
    · exact D9
    · rw [← (R.dg y hy h).2]; exact (hD _).trans D9
  have fd' : ∀ y < 64, fd D (setG G x d) y = if pr x y then d else fd D G y := fun y hy => by
    unfold fd; rw [dg' y hy]
    by_cases p : pr x y
    · rw [if_pos p, if_pos p, if_neg (by omega)]
    · rw [if_neg p, if_neg p]
  refine ⟨lb' ▸ R.part, fun y h => R.top y ((lb y).mp h), R.kv, ?_, fun y hy h => ?_, fun y hy => ?_, fun e he j hj h => ?_, fun y hy => ?_, ?_⟩
  · refine R.rooms.dec x6 (by omega) (fun y hy => ⟨f9 y hy, ?_⟩) fun y hy => ?_
    · rw [fd' y hy]; split_ifs
      · omega
      · exact f9 y hy
    · rw [fd' y hy]
      by_cases p : pr x y
      · rw [if_pos p, if_pos p]
        have : fd D G y = D := by unfold fd; rw [if_pos (by rcases p with rfl | rfl; exacts [h0, h0'])]
        omega
      · rw [if_neg p, if_neg p]; omega
  · rw [dg' y hy] at h ⊢
    rw [lb]
    by_cases p : pr x y
    · rw [if_pos p]
      rcases p with rfl | rfl
      exacts [⟨hx, hd⟩, ⟨hx', dx'⟩]
    · rw [if_neg p] at h ⊢; exact R.dg y hy h
  · rw [dg' y hy, dg' _ (anti_lt hy)]
    by_cases p : pr x y
    · rw [if_pos p, if_pos (pr_anti.mpr p)]
    · rw [if_neg p, if_neg (fun h => p (pr_anti.mp h))]; exact R.dga y hy
  · rw [setG_bit (by omega) (by omega), Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have mono : ((range 64).filter fun y => dig G y = e) ⊆ (range 64).filter fun y => dig (setG G x d) y = e := fun y hy => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨h1, ?_⟩
      rw [dg' y (mem_range.mp h1), if_neg, h2]
      rintro (rfl | rfl) <;> omega
    rcases h with h | ⟨h1, h⟩
    · have := R.num e he j hj h
      have := card_le_card mono
      omega
    · have ed : e = d := by omega
      subst ed
      have := R.num e he (j + 1) (by omega) h
      have more : insert x (insert (anti x) ((range 64).filter fun y => dig G y = e)) ⊆ (range 64).filter fun y => dig (setG G x e) y = e := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_range.mpr x6, by rw [dg' y x6, if_pos (show pr y y from Or.inl rfl)]⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_range.mpr (anti_lt x6), by rw [dg' _ (anti_lt x6), if_pos (show pr x (anti x) from Or.inr rfl)]⟩
        · exact mono hy
      have := card_le_card more
      rw [card_insert_of_notMem, card_insert_of_notMem] at this
      · omega
      · intro h; have := (mem_filter.mp h).2; omega
      · intro h
        rcases mem_insert.mp h with h | h
        · exact anti_ne h.symm
        · have := (mem_filter.mp h).2; omega
  · rw [pd y hy, pd _ (anti_lt hy)]; exact R.pm y hy
  · refine R.paid.trans (le_of_eq ?_)
    refine sum_congr (filter_congr fun y hy => ?_) fun _ _ => rfl
    rw [lb, pd y (mem_range.mp hy)]

/-- **A new price** -/
theorem pays (E : Quo T τ) (hc : ∀ v, cost (τ v) = cost v) (hv : x < 64) (h0 : G.testBit (320 + x) = false) (hp : p = 0 ∨ (Lb G x ∧ p ≤ cost (φ x))) :
    Real T τ D cost n K H Z (G ||| 3 <<< (320 + (x &&& 62))) (s + p) φ := by
  set G' := G ||| 3 <<< (320 + (x &&& 62)) with hG'
  have bit_ : ∀ q, G'.testBit q = true ↔ G.testBit q = true ∨ ∃ y, pr x y ∧ q = 320 + y := fun q => by
    rw [hG', Nat.testBit_or, Bool.or_eq_true, two_bit hv (by norm_num)]
  have old : ∀ q, (q < 320 ∨ 384 ≤ q) → G'.testBit q = G.testBit q := fun q hq => by
    rw [Bool.eq_iff_iff, bit_]
    constructor
    · rintro (h | ⟨y, h, e⟩)
      · exact h
      · have := pr_lt hv h; omega
    · exact Or.inl
  have pd : ∀ y, G'.testBit (320 + y) = true ↔ G.testBit (320 + y) = true ∨ pr x y := fun y => by
    rw [bit_]
    refine or_congr_right ⟨?_, fun h => ⟨y, h, rfl⟩⟩
    rintro ⟨z, h, e⟩; have : y = z := by omega
    exact this ▸ h
  have lb : Lb G' = Lb G := funext fun y => propext (and_congr_right fun hy => by rw [old _ (Or.inl (by omega))])
  have dg' : ∀ x < 64, dig G' x = dig G x := fun x hx => dig_congr hx fun i hi => old i (Or.inl (by omega))
  refine ⟨lb ▸ R.part, fun y h => R.top y (lb ▸ h), R.kv, ?_, fun y hy h => ?_, fun y hy => ?_, fun d hd j hj h => ?_, fun y hy => ?_, ?_⟩
  · intro j hj y hy; rw [R.rooms j hj y hy]; unfold fd; rw [dg' y hy]
  · rw [dg' y hy] at h ⊢; rw [lb]; exact R.dg y hy h
  · rw [dg' y hy, dg' _ (anti_lt hy)]; exact R.dga y hy
  · rw [old _ (Or.inr (by omega))] at h
    have := R.num d hd j hj h
    rwa [filter_congr (q := fun x => dig G x = d) fun x hx => by rw [dg' x (mem_range.mp hx)]]
  · rw [Bool.eq_iff_iff, pd, pd, R.pm y hy, pr_anti]
  · have h0' : G.testBit (320 + anti x) = false := by rw [R.pm x hv]; exact h0
    have mono : (range 64).filter (fun y => Lb G y ∧ G.testBit (320 + y) = true) ⊆ (range 64).filter (fun y => Lb G' y ∧ G'.testBit (320 + y) = true) := fun y hy => by
      obtain ⟨h1, h2, h3⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h1, lb ▸ h2, (pd y).mpr (Or.inl h3)⟩
    rcases hp with rfl | ⟨hx, hp⟩
    · exact R.paid.trans (sum_le_sum_of_subset mono)
    · have hx' := R.part.anti x hx
      have n1 : anti x ∉ (range 64).filter (fun y => Lb G y ∧ G.testBit (320 + y) = true) := fun h => by have := (mem_filter.mp h).2.2; rw [h0'] at this; simp at this
      have n2 : x ∉ insert (anti x) ((range 64).filter (fun y => Lb G y ∧ G.testBit (320 + y) = true)) := fun h => by
        rcases mem_insert.mp h with h | h
        · exact anti_ne h.symm
        · have := (mem_filter.mp h).2.2; rw [h0] at this; simp at this
      have more : insert x (insert (anti x) ((range 64).filter (fun y => Lb G y ∧ G.testBit (320 + y) = true))) ⊆ (range 64).filter (fun y => Lb G' y ∧ G'.testBit (320 + y) = true) := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_range.mpr hv, lb ▸ hx, (pd _).mpr (Or.inr (Or.inl rfl))⟩
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_range.mpr (anti_lt hv), lb ▸ hx'.1, (pd _).mpr (Or.inr (Or.inr rfl))⟩
        · exact mono hy
      have := sum_le_sum_of_subset (f := fun y => cost (φ y)) more
      rw [sum_insert n2, sum_insert n1] at this
      rw [hx'.2, hc] at this
      have := R.paid
      omega

/-- the prices stay below the budget -/
theorem budget {B : ℕ} (sum : ∑ v, cost v ≤ 2 * B) : s ≤ B := by
  have h := R.paid
  have : ∑ x ∈ (range 64).filter (fun x => Lb G x ∧ G.testBit (320 + x) = true), cost (φ x) ≤ ∑ v, cost v := by
    rw [← sum_image (f := cost) (g := φ) fun x hx y hy e => R.part.inj _ _ (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 e]
    exact sum_le_sum_of_subset (subset_univ _)
  omega

end Real
end Lines.Gen

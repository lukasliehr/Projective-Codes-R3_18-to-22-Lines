import Lines.PriceCls
import Lines.PriceDegK

/-! # Lists of degrees that do not occur, by weights that depend on the degree only: soundness

`gains_le`: for a checked template the sum over all vertices of the number `gains[degree]` is at most 0. `Deg.cut`: so a list `l` of numbers of lines with `dot gains l > 0` does not occur.
`cover_cut`: every hull has one of the lists in `L`, if each of the other lists of the enumeration is cut by one of the templates. -/

noncomputable section
open Finset
namespace Lines.Price
open Tammes Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {n : ℕ} {l : List ℕ} {Tt : Tb} {c A E H : ℕ}

/-- the weights and coefficients for all pairs of degrees -/
def degW (c A E : ℕ) : ColW where
  w a := -(wt A (a % c) : ℤ)
  n a b _ _ := fn (eD c E (a % c) (b % c))
  q a b _ _ := fq (eD c E (a % c) (b % c))
  b _ _ _ _ := 0

theorem eD_comm (c E x y : ℕ) : eD c E x y = eD c E y x := by
  rcases lt_trichotomy x y with h | h | h
  · have a : Nat.ble x y = true := Nat.ble_eq.mpr h.le
    have b : Nat.ble y x = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    unfold eD; rw [a, b]
  · rw [h]
  · have a : Nat.ble y x = true := Nat.ble_eq.mpr h.le
    have b : Nat.ble x y = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    unfold eD; rw [a, b]
theorem eD_lt (c E x y : ℕ) : eD c E x y < 1048576 := Nat.mod_lt _ (by norm_num)

theorem degW_ok (c A E : ℕ) : (degW c A E).Ok where
  n0 _ _ _ _ := Int.natCast_nonneg _
  q0 _ _ _ _ := Int.natCast_nonneg _
  ne i j k l := by simp only [degW, eD_comm c E (i % c)]
  qe i j k l := by simp only [degW, eD_comm c E (i % c)]
  be _ _ _ _ := rfl
  no _ _ _ _ := rfl
  qo _ _ _ _ := rfl
  bo _ _ _ _ := rfl

/-- the bound of a tile -/
def degP (K c H : ℕ) (p q r : ℕ × ℕ) : ℤ := K - ((fld H (p.1 % c) + (fld H (q.1 % c) + fld H (r.1 % c)) : ℕ) : ℤ)

theorem cof_small {W e : ℕ} (h : e < 1048576) : cof W e 0 = (-(W : ℤ), (fn e : ℤ), (fq e : ℤ), 0) := by
  have a : fb e = 0 := by show e >>> 20 % 1024 = 0; rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by simpa using h)]
  unfold cof; rw [a]; simp

theorem tile3_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tt) {K x y z : ℕ} (ok : tile3 Tt K c A E H x y z = true) :
    TileBound c0 (cof (wt A x + wt A y) (eD c E x y) 0) (cof (wt A y + wt A z) (eD c E y z) 0) (cof (wt A z + wt A x) (eD c E z x) 0) (K - ((fld H x + (fld H y + fld H z) : ℕ) : ℤ)) := by
  unfold tile3 at ok
  simp only [force_eq, sd_eq, and2_iff, nadd, nsub, nmul] at ok
  obtain ⟨hN, hp, hM, hl⟩ := ok
  have hN := Nat.le_of_ble_eq_true hN
  have hp := Nat.le_of_ble_eq_true hp
  have hM := Nat.le_of_ble_eq_true hM
  refine g _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ fun r hr i0 i1 i2 hi => ?_
  iterate 6 exact Int.natCast_nonneg _
  refine (face_nodes h t hN hM hl hr hi).trans (le_of_eq ?_)
  rw [Nat.cast_sub hp]; push_cast; ring

theorem tilesK_sound {K : ℕ} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tt) (ok : tilesK Tt K c A E H = true) (p q r : ℕ × ℕ) (hp : p.1 < c ∧ p.2 < c) (hq : q.1 < c ∧ q.2 < c)
    (hr : r.1 < c ∧ r.2 < c) : ColTile c0 (degW c A E) (degP K c H) p q r := by
  refine ColTile.of_sorted (degW_ok c A E) (fun p => p.1) (ok := fun p => p.1 < c ∧ p.2 < c) (fun p q r => ?_) (fun p q r => ?_) (fun p q r hp hq hr a b => ?_) p q r hp hq hr
  · unfold degP; congr 2; omega
  · unfold degP; congr 2; omega
  · have key := tile3_sound g h t (rec_true (all_iff.mp (rec_true (all_iff.mp (all_iff.mp ok _ hp.1) _ hq.1) (Nat.ble_eq.mpr a)) _ hr.1) (Nat.ble_eq.mpr b))
    rw [cof_small (eD_lt ..), cof_small (eD_lt ..), cof_small (eD_lt ..)] at key
    have f (x y z : ℕ × ℕ) (hx : x.1 < c) (hy : y.1 < c) : (degW c A E).f x y z = (-((wt A x.1 + wt A y.1 : ℕ) : ℤ), (fn (eD c E x.1 y.1) : ℤ), (fq (eD c E x.1 y.1) : ℤ), 0) := by
      unfold ColW.f degW; simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Prod.mk.injEq, and_true]; push_cast; ring
    unfold ColTile degP
    rw [f p q r hp.1 hq.1, f q r p hq.1 hr.1, f r p q hr.1 hp.1, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1, Nat.mod_eq_of_lt hr.1]
    exact_mod_cast key

theorem gain_le {lo i : ℕ} : ((gain lo A H i - ((lo + i : ℕ) : ℤ) * ((fld H i : ℤ) - 1073741824) : ℤ) : ℝ) ≤ 2 * Real.pi * (-(wt A i : ℤ) : ℤ) * 2 ^ 16 := by
  have e : gain lo A H i - ((lo + i : ℕ) : ℤ) * ((fld H i : ℤ) - 1073741824) = -((4117748322926592 * wt A i / 10000000000 + 1 : ℕ) : ℤ) := by
    show (((lo + i) * fld H i : ℕ) : ℤ) - ((1073741824 * (lo + i) + (4117748322926592 * wt A i / 10000000000 + 1) : ℕ) : ℤ) - _ = _
    push_cast; ring
  rw [e]
  have a : 4117748322926592 * wt A i ≤ 10000000000 * (4117748322926592 * wt A i / 10000000000 + 1) := by omega
  generalize 4117748322926592 * wt A i / 10000000000 + 1 = m at a ⊢
  have a : ((4117748322926592 * wt A i : ℕ) : ℝ) ≤ ((10000000000 * m : ℕ) : ℝ) := by exact_mod_cast a
  have b := mul_le_mul_of_nonneg_left pi_hi.le (Nat.cast_nonneg (α := ℝ) (wt A i))
  push_cast at a ⊢
  linarith

variable {τ : Equiv.Perm (Fin N)} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ}

theorem gains_le (M : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (G : Grid c0 n l) (sm : Small n l) (t : TbOk n l Tt) (ok : tilesOK Tt c A E H = true) {lo : ℕ}
    (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + c) : ∑ v, gain lo A H ((T.nbr v).card - lo) ≤ 0 := by
  have r := M.sphere.toRegular
  set κ : Fin N → ℕ := fun v => (T.nbr v).card - lo with hκ
  have k v : κ v < c := by have := reg v; simp only [hκ]; omega
  let P : ℕ → ℤ := fun i => gain lo A H i - ((lo + i : ℕ) : ℤ) * ((fld H i : ℤ) - 1073741824)
  have a := sum_colours_int r M.toMetric s h1 (degW_ok c A E) κ (ok := (· < c)) k (fun p q r a b d => tilesK_sound G sm t ok p q r a b d) (V := P) fun i hi => by
    show ((P i : ℤ) : ℝ) ≤ 2 * Real.pi * ((-(wt A (i % c) : ℤ) : ℤ) : ℝ) * 2 ^ 16
    rw [Nat.mod_eq_of_lt hi]; exact gain_le
  have m v : κ v % c = κ v := Nat.mod_eq_of_lt (k v)
  have e (x u : Fin N) : degP 3221225472 c H (pairs T κ x u).1 (pairs T κ x u).2.1 (pairs T κ x u).2.2 = (1073741824 - (fld H (κ x) : ℤ)) + (1073741824 - (fld H (κ u) : ℤ)) + (1073741824 - (fld H (κ (T.turn x u)) : ℤ)) := by
    unfold degP pairs; simp only [m]; push_cast; ring
  simp only [e, sum_add_distrib] at a
  have a1 : ∑ x, ∑ u ∈ T.nbr x, (1073741824 - (fld H (κ u) : ℤ)) = ∑ x, ∑ u ∈ T.nbr x, (1073741824 - (fld H (κ x) : ℤ)) := Wide.sum_turn r fun x _ => 1073741824 - (fld H (κ x) : ℤ)
  have a2 : ∑ x, ∑ u ∈ T.nbr x, (1073741824 - (fld H (κ (T.turn x u)) : ℤ)) = ∑ x, ∑ u ∈ T.nbr x, (1073741824 - (fld H (κ x) : ℤ)) := by
    rw [← Wide.sum_turn r fun x u => 1073741824 - (fld H (κ (T.turn x u)) : ℤ)]
    exact sum_congr rfl fun x _ => sum_congr rfl fun u hu => by rw [(r.corner (mem_nbr.mp hu)).b.next]
  rw [a2, a1] at a
  have b : ∑ v, gain lo A H (κ v) = ∑ v, P (κ v) - ∑ x, ∑ u ∈ T.nbr x, (1073741824 - (fld H (κ x) : ℤ)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_const, nsmul_eq_mul]
    have : lo + κ v = (T.nbr v).card := by have := reg v; simp only [hκ]; omega
    show _ = gain lo A H (κ v) - ((lo + κ v : ℕ) : ℤ) * _ - _
    rw [this]; push_cast; ring
  rw [b]; linarith

/-- one inequality for the degrees of all vertices -/
def Cut (T : Atlas N) (lo : ℕ) (t : List ℤ) : Prop := ∑ v, t.getD ((T.nbr v).card - lo) 0 ≤ 0

theorem gains_cut (M : IsHull T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (G : Grid c0 n l) (sm : Small n l) (t : TbOk n l Tt) {lo : ℕ} (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + c)
    (ok : tilesOK Tt c A E H = true) : Cut T lo (gains lo A H c) := by
  refine (le_of_eq (sum_congr rfl fun v _ => ?_)).trans (gains_le M s h1 G sm t ok reg)
  have := reg v
  unfold gains
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl

theorem dot_eq : ∀ (t : List ℤ) (l : List ℕ), dot t l = ∑ j ∈ range l.length, (l.getD j 0 : ℤ) * t.getD j 0
  | [], l => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | a :: t, b :: l => by
    rw [dot, dot_eq t l, List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]; ring

theorem Deg.cut {lo : ℕ} {l : List ℕ} {t : List ℤ} (D : Deg T lo l) (C : Cut T lo t) : dot t l ≤ 0 := by
  classical
  unfold Cut at C
  have a := sum_fiberwise_of_maps_to (s := univ) (t := range l.length) (g := fun v => (T.nbr v).card - lo) (fun v _ => mem_range.mpr (by have := D.bd v; omega)) fun v => t.getD ((T.nbr v).card - lo) 0
  rw [← a] at C
  have b : ∑ j ∈ range l.length, ∑ v ∈ univ.filter (fun v => (T.nbr v).card - lo = j), t.getD ((T.nbr v).card - lo) 0 = 2 * dot t l := by
    rw [dot_eq, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have e : (univ.filter fun v => (T.nbr v).card - lo = j) = univ.filter fun v => (T.nbr v).card = lo + j := filter_congr fun v _ => by have := D.bd v; omega
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, e, D.num j (mem_range.mp hj), nsmul_eq_mul]; push_cast; ring
  rw [b] at C; omega

/-- the list is in `L` or cut by one of the inequalities `Ts` -/
def listOK (L : List (List ℕ)) (Ts : List (List ℤ)) (l : List ℕ) : Bool := decide (l ∈ L) || Ts.any fun t => decide (0 < dot t l)

/-- **Every hull has one of the lists in `L`.** -/
theorem cover_cut {n N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ} (h : N = n + n) (M : IsHullA τ T c0 Y R g) {lo k : ℕ}
    (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {L : List (List ℕ)} {Ts : List (List ℤ)} (C : ∀ t ∈ Ts, Cut T lo t) (ok : allQ (listOK L Ts) k lo n (6 * n - 6) [] = true) :
    ∃ l ∈ L, Deg T lo l := by
  obtain ⟨l, a, D⟩ := cover_of h M reg ok
  unfold listOK at a
  rcases Bool.or_eq_true_iff.mp a with a | a
  · exact ⟨l, of_decide_eq_true a, D⟩
  · obtain ⟨t, ht, b⟩ := List.any_eq_true.mp a
    exact absurd (D.cut (C t ht)) (not_le.mpr (of_decide_eq_true b))

end Lines.Price
end
#print axioms Lines.Price.gains_cut
#print axioms Lines.Price.cover_cut

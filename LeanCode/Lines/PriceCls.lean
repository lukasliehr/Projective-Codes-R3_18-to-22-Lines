import Lines.Price

/-! # The classes of degrees of `n` lines

For antipodal points the number of vertices of each degree is even. `Deg T lo l`: all degrees are `lo + j` with `j < l.length`, and `2 * l[j]` vertices have the degree `lo + j`. `cover`: every hull of
`n` lines with bounded degrees has one of the lists that the check `allQ` runs through. `Deg.isClass`: the form `IsClass` of the price modules. -/

noncomputable section
open Finset
namespace Lines.Price
open Tammes Tammes.Hull27 Tammes.Wide
variable {n N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {c0 : ℝ} {Y : Fin N → Tammes.V} {R g : Fin N → Fin N → ℝ}

structure Deg (T : Atlas N) (lo : ℕ) (l : List ℕ) : Prop where
  bd : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + l.length
  num : ∀ j < l.length, (univ.filter fun v => (T.nbr v).card = lo + j).card = 2 * l.getD j 0

/-- `f` holds for all lists of `k` numbers with the sum `n` and the sum `s` of the degrees `d, d + 1, …`; `r`: the numbers before, in reverse order -/
def allQ (f : List ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, n, s, r => !(Nat.beq n 0 && Nat.beq s 0) || f r.reverse
  | k + 1, d, n, s, r => !(Nat.ble (d * n) s && Nat.ble s ((d + k) * n)) || (List.range (n + 1)).all fun a => allQ f k (d + 1) (n - a) (s - d * a) (a :: r)

theorem sum_shift (q : ℕ → ℕ) (k d : ℕ) : ∑ i ∈ range (k + 1), q (d + i) = q d + ∑ i ∈ range k, q (d + 1 + i) := by
  rw [sum_range_succ', Nat.add_zero, Nat.add_comm]; congr 1; exact sum_congr rfl fun i _ => by congr 1; omega

theorem allQ_ok (f : List ℕ → Bool) (q : ℕ → ℕ) : ∀ (k d n s : ℕ) (r : List ℕ), allQ f k d n s r = true → ∑ i ∈ range k, q (d + i) = n → ∑ i ∈ range k, (d + i) * q (d + i) = s →
    f (r.reverse ++ (List.range k).map fun i => q (d + i)) = true
  | 0, d, n, s, r, h, h1, h2 => by
    simp only [range_zero, sum_empty] at h1 h2
    subst h1 h2
    simpa [allQ] using h
  | k + 1, d, n, s, r, h, h1, h2 => by
    have lo : d * n ≤ s := by rw [← h1, ← h2, mul_sum]; exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (by omega)
    have hi : s ≤ (d + k) * n := by rw [← h1, ← h2, mul_sum]; exact sum_le_sum fun i hi => Nat.mul_le_mul_right _ (by have := mem_range.mp hi; omega)
    unfold allQ at h
    rw [Nat.ble_eq.mpr lo, Nat.ble_eq.mpr hi] at h
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h
    rw [sum_shift q] at h1
    rw [sum_shift fun x => x * q x] at h2
    have := allQ_ok f q k (d + 1) (n - q d) (s - d * q d) (q d :: r) (h (q d) (by omega)) (by omega) (by omega)
    rw [List.reverse_cons, List.append_assoc] at this
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine cast (congrArg (fun l => f (r.reverse ++ l) = true) ?_) this
    show q d :: _ = q (d + 0) :: _
    congr 1
    exact List.map_congr_left fun i _ => by show q (d + 1 + i) = q (d + (i + 1)); congr 1; omega

/-- **Every hull of `n` lines has one of the lists of the check.** -/
theorem cover_of (h : N = n + n) (H : IsHullA τ T c0 Y R g) {lo k : ℕ} (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {f : List ℕ → Bool}
    (ok : allQ f k lo n (6 * n - 6) [] = true) : ∃ l, f l = true ∧ Deg T lo l := by
  classical
  have ev (d : ℕ) : ∃ m, (univ.filter fun v => (T.nbr v).card = d).card = 2 * m := by
    rw [card_filter]
    exact sum_even H.anti.inv H.anti.ne (fun v => if (T.nbr v).card = d then 1 else 0) fun v => by rw [H.degree]
  choose q hq using ev
  have fib (f : ℕ → ℕ) : ∑ v, f (T.nbr v).card = ∑ i ∈ range k, 2 * (f (lo + i) * q (lo + i)) := by
    have a := sum_fiberwise_of_maps_to (s := univ) (t := range k) (g := fun v => (T.nbr v).card - lo) (fun v _ => mem_range.mpr (by have := reg v; omega)) fun v => f (T.nbr v).card
    rw [← a]
    refine sum_congr rfl fun i _ => ?_
    have e : (univ.filter fun v => (T.nbr v).card - lo = i) = univ.filter fun v => (T.nbr v).card = lo + i := filter_congr fun v _ => by have := reg v; omega
    rw [e, sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, hq, smul_eq_mul]; ring
  have a := fib fun _ => 1
  have b := fib fun d => d
  simp only [one_mul] at a
  rw [← mul_sum] at a b
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at a
  have d : (∑ v, (T.nbr v).card) + 12 = 6 * N := H.degsum
  have key := allQ_ok _ q k lo n (6 * n - 6) [] ok (by omega) (by omega)
  rw [List.reverse_nil, List.nil_append] at key
  refine ⟨_, key, ⟨fun v => ?_, fun j hj => ?_⟩⟩
  · rw [List.length_map, List.length_range]; exact reg v
  · rw [List.length_map, List.length_range] at hj
    rw [hq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem cover (h : N = n + n) (H : IsHullA τ T c0 Y R g) {lo k : ℕ} (reg : ∀ v, lo ≤ (T.nbr v).card ∧ (T.nbr v).card < lo + k) {L : List (List ℕ)}
    (ok : allQ (fun l => decide (l ∈ L)) k lo n (6 * n - 6) [] = true) : ∃ l ∈ L, Deg T lo l :=
  let ⟨l, a, b⟩ := cover_of h H reg ok
  ⟨l, of_decide_eq_true a, b⟩

/-- the list `l` and the class `c, dg, q` are the same -/
def isCls (lo : ℕ) (l : List ℕ) (c dg q : ℕ) : Bool :=
  ((List.range l.length).all fun j => Nat.beq (l.getD j 0) 0 || (List.range c).any fun i => Nat.beq (dgr dg i) (lo + j)) &&
    (List.range c).all fun i => Nat.ble lo (dgr dg i) && Nat.blt (dgr dg i) (lo + l.length) && Nat.beq (l.getD (dgr dg i - lo) 0) (cnt q i)

theorem Deg.isClass {lo : ℕ} {l : List ℕ} {c dg q : ℕ} (D : Deg T lo l) (ok : isCls lo l c dg q = true) : IsClass T c dg q := by
  classical
  unfold isCls at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at ok
  obtain ⟨a, b⟩ := ok
  refine ⟨fun v => ?_, fun i hi => ?_⟩
  · have h := D.bd v
    rcases a ((T.nbr v).card - lo) (by omega) with e | ⟨i, hi, e⟩
    · have := D.num ((T.nbr v).card - lo) (by omega)
      rw [e, mul_zero, card_eq_zero] at this
      exact absurd (mem_filter.mpr ⟨mem_univ v, by omega⟩) (this ▸ notMem_empty v)
    · exact ⟨i, hi, by omega⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := b i hi
    have := D.num (dgr dg i - lo) (by omega)
    rw [h3, show lo + (dgr dg i - lo) = dgr dg i by omega] at this
    exact this

/-- the form of the library for degrees 4 to 7 -/
theorem Deg.counts {l : List ℕ} (D : Deg T 4 l) (h : l.length = 4) : Counts T (l.map (2 * ·)) := fun k a b => by
  have := D.num (k - 4) (by omega)
  rw [show 4 + (k - 4) = k by omega] at this
  rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl

end Lines.Price
end
#print axioms Lines.Price.cover
#print axioms Lines.Price.Deg.isClass
#print axioms Lines.Price.Deg.counts

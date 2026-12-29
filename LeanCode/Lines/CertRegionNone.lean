import Lines.CertRegion

/-! # A region around a configuration that is not optimal is empty

Besides the best configuration `X` there may be configurations `Y` whose largest inner product is only a little larger than `c`. No table of angles excludes a box around them. Here the passes start from `Y` itself as
reference: `n` unit vectors with the directions of a table of integers. `none_region`: if every branch of the tree of passes ends in an empty interval, no configuration with all inner products at most `c` lies in the region.
`NearR.move`: a region that is given by differences to `X` lies in a region that is given by differences to `Y`. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

variable {n N : ℕ}

/-- a row of the table as a vector -/
def rowV (T : List (List Int)) (i : ℕ) : V := !₂[(co T i 0 : ℝ), (co T i 1 : ℝ), (co T i 2 : ℝ)]
/-- the unit vectors with the directions of the table -/
def dirV (n : ℕ) (T : List (List Int)) (i : Fin n) : V := (1 / ‖rowV T i‖) • rowV T i

/-- all rows have length `10 ^ 12` up to `5`, and the rows `n, n + 1, ..` are the antipodes -/
def dirOk (n : ℕ) (T : List (List Int)) : Bool := (List.range n).all fun i => decide ((10 ^ 12 - 5) ^ 2 ≤ gr T i i ∧ gr T i i ≤ (10 ^ 12 + 5) ^ 2) &&
  decide (co T (i + n) 0 = -co T i 0 ∧ co T (i + n) 1 = -co T i 1 ∧ co T (i + n) 2 = -co T i 2)

theorem dir_ok {T : List (List Int)} (h : dirOk n T = true) (hn : N = n + n) : OnSphere (dirV n T) ∧ NearT T (lift hn (dirV n T)) := by
  have key (i : Fin n) : |‖rowV T i‖ - 10 ^ 12| ≤ 5 ∧ ∀ m : Fin 3, co T (i + n) m = -co T i m := by
    have k := List.all_eq_true.mp h i (List.mem_range.mpr i.2)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k
    obtain ⟨⟨a, b⟩, c0, c1, c2⟩ := k
    refine ⟨?_, fun m => by fin_cases m <;> assumption⟩
    have e : ‖rowV T i‖ ^ 2 = (gr T i i : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [rowV, Real.norm_eq_abs, sq_abs, gr]
      push_cast
      ring
    have a' : ((10 : ℝ) ^ 12 - 5) ^ 2 ≤ ‖rowV T i‖ ^ 2 := by rw [e]; exact_mod_cast a
    have b' : ‖rowV T i‖ ^ 2 ≤ ((10 : ℝ) ^ 12 + 5) ^ 2 := by rw [e]; exact_mod_cast b
    have a2 := (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).mp a'
    have b2 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp b'
    rw [abs_le]; constructor <;> linarith
  have pos (i : Fin n) : 0 < ‖rowV T i‖ := by have := abs_le.mp (key i).1; linarith [this.1]
  have cl (i : Fin n) (m : Fin 3) : |dirV n T i m - (co T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11 := by
    have p := pos i
    have hc : |(co T i m : ℝ)| ≤ ‖rowV T i‖ := by
      have := PiLp.norm_apply_le (rowV T i) m
      have e : rowV T i m = (co T i m : ℝ) := by fin_cases m <;> simp [rowV]
      rwa [e, Real.norm_eq_abs] at this
    have e : dirV n T i m - (co T i m : ℝ) / 10 ^ 12 = (co T i m : ℝ) / ‖rowV T i‖ * ((10 ^ 12 - ‖rowV T i‖) / 10 ^ 12) := by
      have e : rowV T i m = (co T i m : ℝ) := by fin_cases m <;> simp [rowV]
      simp only [dirV, PiLp.smul_apply, smul_eq_mul, e]
      field_simp
    rw [e, abs_mul, abs_div, abs_div, abs_of_pos p, abs_of_pos (by positivity : (0:ℝ) < 10 ^ 12)]
    have h1 : |(co T i m : ℝ)| / ‖rowV T i‖ ≤ 1 := (div_le_one p).mpr hc
    have h2 : |10 ^ 12 - ‖rowV T i‖| / 10 ^ 12 ≤ 1 / 10 ^ 11 := by
      rw [abs_sub_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(key i).1]
    calc _ ≤ 1 * (|10 ^ 12 - ‖rowV T i‖| / 10 ^ 12) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h2
  refine ⟨fun i => ?_, fun i m => ?_⟩
  · rw [dirV, norm_smul, norm_div, norm_one, norm_norm, one_div, inv_mul_cancel₀ (pos i).ne']
  · unfold lift
    split
    · rename_i q; exact cl ⟨i, q⟩ m
    · rename_i q
      have e := (key ⟨i - n, by have := i.2; omega⟩).2 m
      have e' : (i : ℕ) - n + n = i := by omega
      simp only [e'] at e
      rw [e]
      have := cl ⟨i - n, by have := i.2; omega⟩ m
      rw [PiLp.neg_apply, ← abs_neg]
      push_cast
      convert this using 2
      ring

/-- the inner product of one pair of the table is larger than `hi / 10 ^ 15`, the bound of `c` -/
def overOk (T : List (List Int)) (hi : ℕ) (E : List (Fin N × Fin N)) : Bool := E.any fun e => !(Nat.beq e.1.1 e.2.1) && decide ((hi : ℤ) * 10 ^ 9 + 61 * 10 ^ 12 < gr T e.1 e.2)

/-- **No configuration in the region.** `D`: the data of the reference `Y`, without contacts. -/
theorem none_region {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} (cl : (lo : ℝ) / 10 ^ 15 ≤ c) (ch : c ≤ (hi : ℝ) / 10 ^ 15) (dir : dirOk n D.T = true) (con : D.C = []) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgIn D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOk D q hi (10 ^ 15) B (reps es) s = true) (tr : Tree n m es 0 1 s) {E : List (Fin N × Fin N)}
    (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E) (ov : overOk D.T hi E = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodT D.T) (lift h Z) → False := by
  obtain ⟨sp, ne⟩ := dir_ok dir h
  have c1 : -1 ≤ c := by have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
                         linarith
  have r : RefL h D.T D.C lo hi c (dirV n D.T) := ⟨cl, ch, sp, ne, fun i j k => by rw [con] at k; cases k⟩
  obtain ⟨e, he, o⟩ := List.any_eq_true.mp ov
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at o
  obtain ⟨o1, o2⟩ := o
  have ne' : e.1 ≠ e.2 := by intro q; rw [q] at o1; simp at o1
  have big : c + 61 / 10 ^ 12 < prodT D.T e.1 e.2 := by
    have o3 : (hi : ℝ) * 10 ^ 9 + 61 * 10 ^ 12 < (gr D.T e.1 e.2 : ℝ) := by exact_mod_cast o2
    have e4 : (hi : ℝ) / 10 ^ 15 + 61 / 10 ^ 12 = (hi * 10 ^ 9 + 61 * 10 ^ 12) / 10 ^ 24 := by ring
    unfold prodT
    calc c + 61 / 10 ^ 12 ≤ (hi : ℝ) / 10 ^ 15 + 61 / 10 ^ 12 := by linarith
      _ < _ := by rw [e4]; exact div_lt_div_of_pos_right o3 (by positivity)
  intro Z hZ near
  have cong := RefL.region r hes h2 h3 (by rw [con]; rfl) pl qp inn st one_pos tr hE hB hM (del' := 0)
    (fun W hW nW => by
      have k := abs_le.mp (nW.1 e he)
      have := (hW.lift h c1).2 _ _ ne'
      linarith [k.1]) (by norm_num) Z hZ near
  have sY := (CongruentL.sepL cong.symm hZ).lift h c1
  have k := abs_le.mp (gr_sound ne sY.1 e.1 e.2)
  have := sY.2 _ _ ne'
  unfold prodT at big
  linarith [k.1]

/-- the region `B` around the table `T` lies in the region `B'` around the table `T'` -/
def mvOk (T T' : List (List Int)) (q : ℕ) : List (Rg N) → List (Rg N) → Bool
  | [], [] => true
  | r :: l, r' :: l' => (decide (r.a = r'.a ∧ r.b = r'.b) && decide (gr T' r.a r.b * q - r'.lo * 10 ^ 24 ≤ gr T r.a r.b * q - r.lo * 10 ^ 24) &&
      (!r'.up || (r.up && decide (gr T r.a r.b * q + r.hi * 10 ^ 24 ≤ gr T' r.a r.b * q + r'.hi * 10 ^ 24)))) && mvOk T T' q l l'
  | _, _ => false

theorem NearR.move {T T' : List (List Int)} {q : ℕ} (qp : 0 < q) {M : List (Triple N)} {Y : Fin N → V} {B B' : List (Rg N)} (h : mvOk T T' q B B' = true) (k : NearR B q M (prodT T) Y) : NearR B' q M (prodT T') Y := by
  refine ⟨?_, k.2⟩
  replace k := k.1
  have q0 : (0:ℝ) < q := by exact_mod_cast qp
  induction B generalizing B' with
  | nil => cases B' with
    | nil => intro r hr; cases hr
    | cons _ _ => simp [mvOk] at h
  | cons r l ih => cases B' with
    | nil => simp [mvOk] at h
    | cons r' l' =>
      simp only [mvOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨ea, eb⟩, h1⟩, h2⟩, h3⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨k1, k2⟩ := k r (List.mem_cons_self ..)
        rw [← ea, ← eb]
        unfold prodT at k1 k2 ⊢
        have h1' : (gr T' r.a r.b : ℝ) * q - x.lo * 10 ^ 24 ≤ gr T r.a r.b * q - r.lo * 10 ^ 24 := by exact_mod_cast h1
        have w : (0:ℝ) < q * 10 ^ 24 := by positivity
        refine ⟨?_, fun u => ?_⟩
        · have : (gr T' r.a r.b : ℝ) / 10 ^ 24 - x.lo / q ≤ (gr T r.a r.b : ℝ) / 10 ^ 24 - r.lo / q := by
            rw [div_sub_div _ _ (by positivity) q0.ne', div_sub_div _ _ (by positivity) q0.ne']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        · obtain ⟨u', h2⟩ := h2.resolve_left (by rw [u]; decide)
          have h2' : (gr T r.a r.b : ℝ) * q + r.hi * 10 ^ 24 ≤ gr T' r.a r.b * q + x.hi * 10 ^ 24 := by exact_mod_cast h2
          have : (gr T r.a r.b : ℝ) / 10 ^ 24 + r.hi / q ≤ (gr T' r.a r.b : ℝ) / 10 ^ 24 + x.hi / q := by
            rw [div_add_div _ _ (by positivity) q0.ne', div_add_div _ _ (by positivity) q0.ne']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [k2 u']
      · exact ih h3 (fun r hr => k r (List.mem_cons_of_mem _ hr)) x hx

end Lines.LocK
#print axioms Lines.LocK.none_region
#print axioms Lines.LocK.NearR.move

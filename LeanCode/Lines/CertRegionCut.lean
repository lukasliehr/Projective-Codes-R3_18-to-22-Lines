import Lines.CertRegionNone

/-! # A region without configurations that is divided into cells

Every cell has its own reference table (`none_region`). `abs`: the bounds are bounds of the inner products themselves (reference value 0). `none_cut`: a region is empty if the two parts are empty that arise
when the inner product of one pair (and of its antipode) is bounded by `v / q` from above or from below. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

variable {N n : ℕ}

/-- the reference values `t / 10 ^ 24` -/
def prodI (t : Fin N → Fin N → ℤ) : Fin N → Fin N → ℝ := fun i j => (t i j : ℝ) / 10 ^ 24

/-- the region `B` relative to `t` lies in the region `B'` relative to `t'` -/
def mvI (t t' : Fin N → Fin N → ℤ) (q : ℕ) : List (Rg N) → List (Rg N) → Bool
  | [], [] => true
  | r :: l, r' :: l' => (decide (r.a = r'.a ∧ r.b = r'.b) && decide (t' r.a r.b * q - r'.lo * 10 ^ 24 ≤ t r.a r.b * q - r.lo * 10 ^ 24) &&
      (!r'.up || (r.up && decide (t r.a r.b * q + r.hi * 10 ^ 24 ≤ t' r.a r.b * q + r'.hi * 10 ^ 24)))) && mvI t t' q l l'
  | _, _ => false

theorem NearR.moveI {t t' : Fin N → Fin N → ℤ} {q : ℕ} (qp : 0 < q) {M : List (Triple N)} {Y : Fin N → V} {B B' : List (Rg N)} (h : mvI t t' q B B' = true) (k : NearR B q M (prodI t) Y) : NearR B' q M (prodI t') Y := by
  refine ⟨?_, k.2⟩
  replace k := k.1
  have q0 : (0:ℝ) < q := by exact_mod_cast qp
  induction B generalizing B' with
  | nil => cases B' with
    | nil => intro r hr; cases hr
    | cons _ _ => simp [mvI] at h
  | cons r l ih => cases B' with
    | nil => simp [mvI] at h
    | cons r' l' =>
      simp only [mvI, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨ea, eb⟩, h1⟩, h2⟩, h3⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨k1, k2⟩ := k r (List.mem_cons_self ..)
        rw [← ea, ← eb]
        unfold prodI at k1 k2 ⊢
        have h1' : (t' r.a r.b : ℝ) * q - x.lo * 10 ^ 24 ≤ t r.a r.b * q - r.lo * 10 ^ 24 := by exact_mod_cast h1
        have w : (0:ℝ) < q * 10 ^ 24 := by positivity
        refine ⟨?_, fun u => ?_⟩
        · have : (t' r.a r.b : ℝ) / 10 ^ 24 - x.lo / q ≤ (t r.a r.b : ℝ) / 10 ^ 24 - r.lo / q := by
            rw [div_sub_div _ _ (by positivity) q0.ne', div_sub_div _ _ (by positivity) q0.ne']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith
        · obtain ⟨u', h2⟩ := h2.resolve_left (by rw [u]; decide)
          have h2' : (t r.a r.b : ℝ) * q + r.hi * 10 ^ 24 ≤ t' r.a r.b * q + x.hi * 10 ^ 24 := by exact_mod_cast h2
          have : (t r.a r.b : ℝ) / 10 ^ 24 + r.hi / q ≤ (t' r.a r.b : ℝ) / 10 ^ 24 + x.hi / q := by
            rw [div_add_div _ _ (by positivity) q0.ne', div_add_div _ _ (by positivity) q0.ne']
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          linarith [k2 u']
      · exact ih h3 (fun r hr => k r (List.mem_cons_of_mem _ hr)) x hx

/-- no configuration at `c` in the region `B` (bounds of the inner products themselves) -/
def NoneIn (h : N = n + n) (c : ℝ) (q : ℕ) (M : List (Triple N)) (B : List (Rg N)) : Prop := ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodI fun _ _ => 0) (lift h Z) → False

/-- the pair `a b` or its antipode -/
def isPair (h : N = n + n) (a b : Fin N) (r : Rg N) : Prop := (r.a = a ∧ r.b = b) ∨ (r.a = tau h a ∧ r.b = tau h b)
instance (h : N = n + n) (a b : Fin N) (r : Rg N) : Decidable (isPair h a b r) := by unfold isPair; infer_instance

/-- the inner product of the pair is at most `v / q` -/
def below (h : N = n + n) (a b : Fin N) (v : ℕ) (B : List (Rg N)) : List (Rg N) := B.map fun r => if isPair h a b r then { r with up := true, hi := v } else r
/-- the inner product of the pair is at least `v / q` -/
def above (h : N = n + n) (a b : Fin N) (v : ℕ) (B : List (Rg N)) : List (Rg N) := B.map fun r => if isPair h a b r then { r with lo := -(v : ℤ) } else r

theorem isPair.eq {h : N = n + n} {a b : Fin N} {r : Rg N} (k : isPair h a b r) (Z : Fin n → V) : ⟪lift h Z r.a, lift h Z r.b⟫ = ⟪lift h Z a, lift h Z b⟫ := by
  rcases k with ⟨e, f⟩ | ⟨e, f⟩
  · rw [e, f]
  · rw [e, f, (lift_anti h Z).neg, (lift_anti h Z).neg, inner_neg_neg]

theorem none_cut {h : N = n + n} {c : ℝ} {q : ℕ} {M : List (Triple N)} {B : List (Rg N)} (a b : Fin N) (v : ℕ) (lo : NoneIn h c q M (below h a b v B)) (hi : NoneIn h c q M (above h a b v B)) : NoneIn h c q M B := fun Z hZ k => by
  rcases le_total ⟪lift h Z a, lift h Z b⟫ ((v : ℝ) / q) with s | s
  · refine lo Z hZ ⟨fun r hr => ?_, k.2⟩
    obtain ⟨r0, m, rfl⟩ := List.mem_map.mp hr
    have w := k.1 r0 m
    split_ifs with p
    · refine ⟨w.1, fun _ => ?_⟩
      show ⟪lift h Z r0.a, lift h Z r0.b⟫ - prodI (fun _ _ => 0) r0.a r0.b ≤ (v : ℝ) / q
      rw [p.eq]
      simpa [prodI] using s
    · exact w
  · refine hi Z hZ ⟨fun r hr => ?_, k.2⟩
    obtain ⟨r0, m, rfl⟩ := List.mem_map.mp hr
    have w := k.1 r0 m
    split_ifs with p
    · refine ⟨?_, w.2⟩
      show -(((-(v : ℤ) : ℤ) : ℝ) / q) ≤ ⟪lift h Z r0.a, lift h Z r0.b⟫ - prodI (fun _ _ => 0) r0.a r0.b
      rw [p.eq]
      push_cast
      rw [neg_div, neg_neg]
      simpa [prodI] using s
    · exact w

/-- a cell with its own reference table `T` -/
theorem none_leaf {h : N = n + n} {c : ℝ} {q : ℕ} {M : List (Triple N)} {T : List (List Int)} {B B' : List (Rg N)} (qp : 0 < q) (e : ∀ Z : Fin n → V, SepL c Z → NearR B' q M (prodT T) (lift h Z) → False)
    (m : mvI (fun _ _ => 0) (fun i j => gr T i j) q B B' = true) : NoneIn h c q M B := fun Z hZ k => e Z hZ (k.moveI qp m)

/-- the whole region, given relative to the table `T` of the best configuration -/
theorem none_root {h : N = n + n} {c : ℝ} {q : ℕ} {M : List (Triple N)} {T : List (List Int)} {B B' : List (Rg N)} (qp : 0 < q) (e : NoneIn h c q M B') (m : mvI (fun i j => gr T i j) (fun _ _ => 0) q B B' = true) :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodT T) (lift h Z) → False := fun Z hZ k => e Z hZ (NearR.moveI (t := fun i j => gr T i j) qp m k)

end Lines.LocK
#print axioms Lines.LocK.none_cut
#print axioms Lines.LocK.none_leaf
#print axioms Lines.LocK.none_root

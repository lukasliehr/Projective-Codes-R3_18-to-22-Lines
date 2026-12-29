import Lines.SparseLGeom

noncomputable section
namespace Rows.Sparse
open Finset Tammes Tammes.Hull27 Lines Lines.Gen
open scoped RealInnerProductSpace
variable {N n : ℕ} {τ : Equiv.Perm (Fin N)} {T : Atlas N} {c : ℝ} {Y : Fin N → V}
  {R g : Fin N → Fin N → ℝ} {G H D K Z s : ℕ} {cost : Fin N → ℕ} {φ : ℕ → Fin N} {pr : Prices}

theorem orbit_val (hull : IsHullA τ T c Y R g) (r : Gen.Real T τ D cost n K H Z G s φ)
    (e : Dart) (h : kn H e.1 e.2) : ((orbit e).map (val c Y φ)).sum = 4 * val c Y φ e := by
  obtain ⟨a,b⟩ := e
  have labs := r.kn_lab h
  have ea := (r.part.anti _ labs.1).2
  have eb := (r.part.anti _ labs.2).2
  simp only [orbit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,val,ex,ea,eb,hull.anti.prod,
    real_inner_comm (Y (φ b)) (Y (φ a))]
  ring

theorem expand_val (hull : IsHullA τ T c Y R g) (r : Gen.Real T τ D cost n K H Z G s φ)
    (l : List Dart) (h : ∀ e ∈ l, kn H e.1 e.2) :
    ((l.flatMap orbit).map (val c Y φ)).sum = 4 * (l.map (val c Y φ)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,mul_add]
    rw [orbit_val hull r a (h a (by simp)), ih fun e he => h e (by simp [he])]

theorem upper (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h1 : c < 1)
    (B : Bounds pr T c Y) (r : Gen.Real T τ D cost n K H Z G s φ) (U : Finset Dart)
    (hu : ∀ e ∈ U, kn H e.1 e.2) : ∑ e ∈ U, val c Y φ e ≤ 4 * (pr.budget : ℝ) := by
  classical
  let f (e : Dart) := (φ e.1,φ e.2)
  let W (e : Fin N × Fin N) : ℝ := if T.edge e.1 e.2 then 1000000 * ex c Y e.1 e.2 else 0
  have nn (e) : 0 ≤ W e := by
    dsimp [W]; split_ifs with h
    · have dd := sep.2 _ _ (hull.reg.ne h)
      exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr dd) (by linarith))
    · rfl
  have inj : Set.InjOn f (↑U : Set Dart) := by
    intro e he j hj eq
    have le := r.kn_lab (hu e he)
    have lj := r.kn_lab (hu j hj)
    exact Prod.ext (r.part.inj _ _ le.1 lj.1 (congrArg Prod.fst eq)) (r.part.inj _ _ le.2 lj.2 (congrArg Prod.snd eq))
  have sub : ∑ e ∈ U, val c Y φ e = ∑ q ∈ U.image f, W q := by
    rw [sum_image fun i hi j hj e => inj hi hj e]
    apply sum_congr rfl
    intro e he
    simp [W,f,val,r.kn_edge hull.reg (hu e he)]
  rw [sub]
  refine (sum_le_univ_sum_of_nonneg nn).trans ?_
  rw [← Finset.univ_product_univ, sum_product]
  have line (x : Fin N) : ∑ y, W (x,y) = 1000000 * ∑ y ∈ T.nbr x, ex c Y x y := by
    rw [mul_sum]
    change (∑ y : Fin N, if T.edge x y then _ else _) = _
    rw [← sum_filter]
    rfl
  simp_rw [line]
  rw [← mul_sum]
  exact B.budget

theorem cap_val (hull : IsHullA τ T c Y R g) (h0 : 0 ≤ c) (h1 : c < 1)
    (B : Bounds pr T c Y) (r : Gen.Real T τ D cost n K H Z G s φ) {e : Dart} (h : kn H e.1 e.2) :
    val c Y φ e ≤ pr.cap := by
  have lo := hull.toMetric.prod_lo h0 (r.kn_edge hull.reg h)
  apply le_trans _ B.cap
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (div_le_iff₀ (by linarith : 0 < 1-c)).mpr
  nlinarith only [lo]

private theorem overlap (u f : List Dart) (nd : f.Nodup) :
    (u.toFinset ∩ f.toFinset).card = (f.filter (fun e => u.contains e)).length := by
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext x
  simp [and_comm]

/-- Every length exit is tested on its live turn and degree fields. -/
theorem okL_sound (hull : IsHullA τ T c Y R g) (sep : Sep c Y) (h0 : 0 ≤ c) (h1 : c < 1)
    (h2 : 1 ≤ 2*c^2) (B : Bounds pr T c Y) {ds : List Demand}
    (r : Gen.Real T τ D cost n K H Z G s φ) (ok : okL pr ds K H Z G = true) : False := by
  classical
  have core (ls : List Demand) (u : List Dart) (score : ℕ)
      (hu : ∀ e ∈ u, kn H e.1 e.2) (paid : (score : ℝ) ≤ ∑ e ∈ u.toFinset, val c Y φ e)
      (go : run pr H G ls u score = true) : False := by
    induction ls generalizing u score with
    | nil =>
      have lt : 4*pr.budget < score := of_decide_eq_true go
      have ux := upper hull sep h1 B r u.toFinset (fun e h => hu e (List.mem_toFinset.mp h))
      exact (not_lt_of_ge (paid.trans ux)) (by exact_mod_cast lt)
    | cons d t ih =>
      simp only [run,Bool.and_eq_true,decide_eq_true_eq,Demand.ok,List.all_eq_true] at go
      rcases go with ⟨⟨sh,full,nd⟩,gt,more⟩
      let f := d.foot H
      have hf : ∀ e ∈ f, kn H e.1 e.2 := fun e he => seen_eq.mp (full e he)
      have hd : ∀ e ∈ d.edges H, kn H e.1 e.2 := by
        intro e he
        exact hf e (List.mem_flatMap.mpr ⟨e,he, by simp [orbit]⟩)
      have p := demand_bound hull sep h0 h1 h2 B r sh hd (by omega)
      have pf : 4 * (d.pay pr : ℝ) ≤ ∑ e ∈ f.toFinset, val c Y φ e := by
        rw [List.sum_toFinset _ nd]
        change 4 * (d.pay pr : ℝ) ≤ (((d.edges H).flatMap orbit).map (val c Y φ)).sum
        rw [expand_val hull r _ hd]
        linarith
      have shared : ∑ e ∈ u.toFinset ∩ f.toFinset, val c Y φ e ≤
          (pr.cap : ℝ) * ((f.filter fun e => u.contains e).length : ℕ) := by
        have hcap := sum_le_sum (s := u.toFinset ∩ f.toFinset) (g := fun _ => (pr.cap : ℝ))
          (fun e he => cap_val hull h0 h1 B r (hf e (List.mem_toFinset.mp (mem_inter.mp he).2)))
        simpa [sum_const,nsmul_eq_mul,overlap u f nd,mul_comm] using hcap
      refine ih (f ++ u) _ (fun e he => (List.mem_append.mp he).elim (hf e) (hu e)) ?_ more
      rw [List.toFinset_append, union_comm]
      have eq := sum_union_inter (s₁ := u.toFinset) (s₂ := f.toFinset) (f := val c Y φ)
      rw [Nat.cast_add, Nat.cast_sub (Nat.le_of_lt gt), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [paid,pf,shared,eq]
  exact core ds [] 0 (by simp) (by simp) ok

end Rows.Sparse
#print axioms Rows.Sparse.okL_sound

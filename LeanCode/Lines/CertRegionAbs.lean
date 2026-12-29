import Lines.CertRegionCut

/-! # An empty cell with its own reference

The region theorem for bounds of the inner products themselves: `NearR B q M (prodI 0)`. The reference need not lie in the cell. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

variable {D : Inst}

/-- the lower end `a` of the start state is right: `-lo / q` is the bound of the inner product, `t / 10 ^ 24` the value of the reference -/
def loOkA (lo : Int) (q : Nat) (t a : Int) : Bool := le (a * (q * (e12 * e12))) ((-(lo * (e12 * e12)) - t * q - 61 * e12 * q) * sc)
/-- the upper end `a` of the start state is right: `hi / q` is the bound of the inner product -/
def hiOkA (hi : Nat) (q : Nat) (t a : Int) : Bool := le ((hi * (e12 * e12) - t * q + 61 * e12 * q) * sc) (a * (q * (e12 * e12)))

theorem loOkA_sound {lo t a : ℤ} {q : ℕ} (hq : 0 < q) (h : loOkA lo q t a = true) {r : ℝ} (k : -((lo : ℝ) / q) - (t : ℝ) / 10 ^ 24 - 61 / 10 ^ 12 ≤ r) : (a : ℝ) ≤ r * u := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e : (-((lo : ℝ) / q) - (t : ℝ) / 10 ^ 24 - 61 / 10 ^ 12) * (q * (1000000000000 * 1000000000000)) = -(lo * (1000000000000 * 1000000000000)) - t * q - 61 * 1000000000000 * q := by field_simp; ring
  unfold loOkA e12 sc at h
  rw [le_iff] at h
  have a' : (a : ℝ) * (q * (1000000000000 * 1000000000000)) ≤ (-(lo * (1000000000000 * 1000000000000)) - t * q - 61 * 1000000000000 * q) * 4294967296 := by exact_mod_cast h
  have w : (0:ℝ) < q * (1000000000000 * 1000000000000) := by positivity
  unfold u
  refine le_of_mul_le_mul_right (a'.trans ?_) w
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right k w.le]

theorem hiOkA_sound {t a : ℤ} {hi q : ℕ} (hq : 0 < q) (h : hiOkA hi q t a = true) {r : ℝ} (k : r ≤ (hi : ℝ) / q - (t : ℝ) / 10 ^ 24 + 61 / 10 ^ 12) : r * u ≤ (a : ℝ) := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e : ((hi : ℝ) / q - (t : ℝ) / 10 ^ 24 + 61 / 10 ^ 12) * (q * (1000000000000 * 1000000000000)) = hi * (1000000000000 * 1000000000000) - t * q + 61 * 1000000000000 * q := by field_simp; ring
  unfold hiOkA e12 sc at h
  rw [le_iff] at h
  have a' : ((hi : ℝ) * (1000000000000 * 1000000000000) - t * q + 61 * 1000000000000 * q) * 4294967296 ≤ (a : ℝ) * (q * (1000000000000 * 1000000000000)) := by exact_mod_cast h
  have w : (0:ℝ) < q * (1000000000000 * 1000000000000) := by positivity
  unfold u
  refine le_of_mul_le_mul_right (le_trans ?_ a') w
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right k w.le]

/-- the start state contains the cell; without `up` the upper end comes from the bound `ch / cd` of all inner products -/
def rgOkA {N : ℕ} (D : Inst) (q : ℕ) (ch cd : Int) (B : List (Rg N)) : List (Nat × Nat) → List Iv → Bool
  | [], [] => true
  | e :: l, d :: k => (B.any fun r => Nat.beq r.a.1 e.1 && Nat.beq r.b.1 e.2 && !(Nat.beq e.1 e.2) && loOkA r.lo q (gr D.T e.1 e.2) d.lo
      && ((r.up && hiOkA r.hi q (gr D.T e.1 e.2) d.hi) || startCap ch cd (gr D.T e.1 e.2) d)) && rgOkA D q ch cd B l k
  | _, _ => false

/-- the cell lies in the neighbourhood `D.p / D.q` of the reference; only the edges `D.Dg` may gain more -/
def rgInA {N : ℕ} (D : Inst) (q : ℕ) (ch cd : Int) (B : List (Rg N)) : Bool :=
  capsOk D ch cd && B.all fun r => !(Nat.beq r.a.1 r.b.1) && le ((r.lo * (e12 * e12) + gr D.T r.a.1 r.b.1 * q) * D.q) (D.p * (q * (e12 * e12)))
    && (has r.a.1 r.b.1 D.Dg || (r.up && le ((r.hi * (e12 * e12) - gr D.T r.a.1 r.b.1 * q) * D.q) (D.p * (q * (e12 * e12)))) || le ((ch * (e12 * e12) - gr D.T r.a.1 r.b.1 * cd) * D.q) (D.p * (cd * (e12 * e12))))

/-- the bounds of the inner products -/
def BdA {N : ℕ} (B : List (Rg N)) (q : ℕ) (Y : Fin N → V) : Prop :=
  ∀ r ∈ B, -((r.lo : ℝ) / q) ≤ ⟪Y r.a, Y r.b⟫ - prodI (fun _ _ => 0) r.a r.b ∧ (r.up = true → ⟪Y r.a, Y r.b⟫ - prodI (fun _ _ => 0) r.a r.b ≤ (r.hi : ℝ) / q)

theorem rgA_uniform (q0 : 0 < D.q) {Y : Fin D.N → V} {c : ℝ} {q : ℕ} (qp : 0 < q) (hY : Sep c Y) {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) {B : List (Rg D.N)} (h : rgInA D q hc hd B = true)
    (K : BdA B q Y) :
    ∀ r ∈ B, -((D.p : ℝ) / D.q) ≤ ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ∧ (has r.a.1 r.b.1 D.Dg = false → ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q) := fun r hr => by
  simp only [rgInA, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', le_iff] at h
  obtain ⟨⟨n1, l1⟩, u1⟩ := h.2 r hr
  obtain ⟨k1, k2⟩ := K r hr
  simp only [prodI, Int.cast_zero, zero_div, sub_zero] at k1 k2
  have q1 : (0:ℝ) < D.q := by exact_mod_cast q0
  have q2 : (0:ℝ) < q := by exact_mod_cast qp
  have d1 : (0:ℝ) < hd := by exact_mod_cast d0
  have l2 : ((r.lo : ℤ) : ℝ) / q + (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q := by
    have l' : (((r.lo : ℤ) : ℝ) * (1000000000000 * 1000000000000) + gr D.T r.a r.b * q) * D.q ≤ D.p * (q * (1000000000000 * 1000000000000)) := by unfold e12 at l1; exact_mod_cast l1
    rw [div_add_div _ _ q2.ne' (by positivity), div_le_div_iff₀ (by positivity) q1]; linarith
  refine ⟨by linarith, fun hD => ?_⟩
  rcases u1 with (u | ⟨u, v⟩) | v
  · rw [hD] at u; cases u
  · have v' : ((r.hi : ℝ) * (1000000000000 * 1000000000000) - gr D.T r.a r.b * q) * D.q ≤ D.p * (q * (1000000000000 * 1000000000000)) := by unfold e12 at v; exact_mod_cast v
    have e2 : (r.hi : ℝ) / q - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q := by
      rw [div_sub_div _ _ q2.ne' (by positivity), div_le_div_iff₀ (by positivity) q1]; linarith
    linarith [k2 u]
  · have ne : r.a ≠ r.b := by intro e; rw [e] at n1; simp at n1
    have k' : ((hc : ℝ) * (1000000000000 * 1000000000000) - gr D.T r.a r.b * hd) * D.q ≤ D.p * (hd * (1000000000000 * 1000000000000)) := by unfold e12 at v; exact_mod_cast v
    have s := (hY.2 _ _ ne).trans cu
    have e2 : (hc : ℝ) / hd - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q := by
      rw [div_sub_div _ _ d1.ne' (by positivity), div_le_div_iff₀ (by positivity) q1]; linarith
    linarith

/-- the start state is right -/
theorem rgA_start {q : ℕ} (qp : 0 < q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) {c : ℝ} (hY : Sep c Y) {B : List (Rg D.N)} (K : BdA B q Y)
    {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) : ∀ {R : List (ℕ × ℕ)} {s : List Iv}, rgOkA D q hc hd B R s = true → Rt (ex X) (ex Y) R s
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [rgOkA] at h
  | _ :: _, [], h => by simp [rgOkA] at h
  | e :: l, d :: k, h => by
    simp only [rgOkA, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨⟨r, hr, ⟨⟨⟨⟨ha, hb⟩, h2⟩, h3⟩, h4⟩⟩, h5⟩ := h
    refine .cons ?_ (rgA_start qp hX hT hY K d0 cu h5)
    obtain ⟨w1, w2⟩ := K r hr
    simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2
    have ne : r.a ≠ r.b := by
      intro e'
      rw [← ha, ← hb, e'] at h2
      simp at h2
    rw [← ha, ← hb] at h3 h4 ⊢
    have g := gr_sound hT hX r.a r.b
    have g' := abs_le.mp g
    unfold Loc.K.del Loc.K.ip
    rw [ex_val, ex_val, ex_val, ex_val]
    constructor
    · exact loOkA_sound qp h3 (by linarith [g'.1, g'.2])
    · rcases h4 with ⟨h4, h6⟩ | h4
      · exact hiOkA_sound qp h6 (by linarith [w2 h4, g'.1, g'.2])
      · exact startCap_sound d0 h4 ((hY.2 _ _ ne).trans cu) g

/-- `region_lines` for bounds of the inner products themselves; the proof is the same -/
theorem region_linesA {n N : ℕ} (h : N = n + n) {m : ℕ} (es : List (Tm × Tm)) (D : Inst) (hes : D.corners = edgesT 0 es) {A : List N3} (h2 : ok2 n D A = true) (h3 : ok3 n D A = true)
    (pl : placesOk n es D.E = true) {hc hd : ℤ} (d0 : 0 < hd) {B : List (Rg N)} {q : ℕ} (qp : 0 < q) (inn : rgInA D q hc hd B = true) {s : List Iv} (st : rgOkA D q hc hd B (reps es) s = true)
    {p' q' : ℕ} (q0' : 0 < q') (tr : Tree n m es p' q' s)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del' : ℝ} (hdel' : del' = (p' : ℝ) / q')
    {c : ℝ} (hc1 : -1 ≤ c) (cu : c ≤ (hc : ℝ) / hd) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (old : SUniqueL h c X E M p del') :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodI fun _ _ => 0) (lift h Z) → CongruentL Z X := by
  have ok2' := h2
  simp only [ok2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok2'
  have eN : D.N = N := ok2'.1.1.1.1.1.trans h.symm
  have q0 : 0 < D.q := ok2'.1.2
  clear ok2'
  subst eN
  intro Z hZ near
  by_cases small : Near E M p del' (lift h Z)
  · exact old Z hZ small
  obtain ⟨n1, σ, hs, n2⟩ := near
  have anti (W : Fin n → V) (i j : Fin D.N) (e : (j : ℕ) = mate n i) : lift h W j = -lift h W i := by
    have : j = tau h i := Fin.ext (by rw [e, mate_eq, tau_val])
    rw [this]; exact (lift_anti h W).neg i
  have sZ := hZ.lift h hc1
  have uni := rgA_uniform q0 qp sZ d0 cu inn n1
  obtain ⟨K, _⟩ := kn_of_near (E := E) (U := E.filter fun e => !(has e.1.1 e.2.1 D.Dg)) q0 sZ d0 cu (cap := by simp only [rgInA, Bool.and_eq_true] at inn; exact inn.1) hE
    (by
      simp only [upOk, List.all_eq_true, Bool.or_eq_true]
      intro e he
      cases k : has e.1.1 e.2.1 D.Dg with
      | true => exact Or.inl rfl
      | false => exact Or.inr (by rw [List.elem_eq_mem]; simp [he, k]))
    (fun e he => by rw [← hB] at he; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he; exact (uni r hr).1)
    (fun e he => by
      obtain ⟨he, hD⟩ := List.mem_filter.mp he
      rw [← hB] at he; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he; exact (uni r hr).2 (by simpa using hD))
  obtain ⟨R, hR⟩ := map_core D h2 h3 (D := full n D) rfl hM (lift_sphere h hX) hT sZ.1 (fun i j m => by obtain ⟨e, ne⟩ := hC i j m; rw [e]; exact sZ.2 _ _ ne) K hs n2 (anti X) (anti Z)
    fun c' pr mt own sW => absurd (by
      have ma {W : Fin n → V} (i : ℕ) (hi : i < n + n) : ex (lift h W) (mate n i) = -ex (lift h W) i := by
        have hj : mate n i < n + n := by rw [mate_eq]; split_ifs <;> omega
        have := anti W ⟨i, by omega⟩ ⟨mate n i, by omega⟩ rfl
        rw [← ex_val (lift h W) ⟨i, by omega⟩, ← ex_val (lift h W) ⟨mate n i, by omega⟩] at this; exact this
      have a : Anti n (ex (lift h X)) (ex (lift h Z)) := ⟨ma, ma⟩
      rw [hes] at c' pr mt
      simp only [placesOk, Bool.and_eq_true, all_iff, decide_eq_true_eq, List.any_eq_true, List.mem_range] at pl
      obtain ⟨⟨pl, idx⟩, cov⟩ := pl
      obtain ⟨t, fin, r⟩ : ∃ t, finB p' q' t = true ∧ Rt (ex (N := D.N) (lift h X)) (ex (N := D.N) (lift h Z)) (reps es) t := Tree.sound c' pr.two mt a pl idx tr (rgA_start qp (lift_sphere h hX) hT sZ n1 d0 cu st)
      refine ⟨fun e he => ?_, σ, hs, n2⟩
      have mem : ((e.1 : ℕ), (e.2 : ℕ)) ∈ D.E := by rw [← hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩
      obtain ⟨x, hx, px⟩ := cov _ mem
      have dx := placeOk.del a (by have := e.1.2; omega) (by have := e.2.2; omega) px
      have w := r.get x hx
      have hx' : x < t.length := by rw [← List.Forall₂.length_eq r]; exact hx
      have b := finB_sound fin (d := t.getD x ⟨0, 0⟩) (by rw [List.getD_eq_getElem _ _ hx']; exact List.getElem_mem hx')
      rw [dx.2] at w
      unfold In Loc.K.del Loc.K.ip at w
      rw [ex_val, ex_val, ex_val, ex_val] at w
      rw [hp, hdel']
      exact fin_arith (by exact_mod_cast q0') b.1 b.2 w.1 w.2 (gr_sound hT (lift_sphere h hX) e.1 e.2)) small
  refine ⟨R, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  have := hR ⟨i, by have := i.2; show (i : ℕ) < D.N; omega⟩
  simp only [lift, i.2, dif_pos] at this
  simpa using this

/-- **An empty cell**: every branch of the tree of passes from the reference `D.T` ends in an empty interval. -/
theorem none_cell {n N : ℕ} {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} (cl : (lo : ℝ) / 10 ^ 15 ≤ c) (ch : c ≤ (hi : ℝ) / 10 ^ 15) (dir : dirOk n D.T = true) (con : D.C = []) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgInA D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) B (reps es) s = true) (tr : Tree n m es 0 1 s) {E : List (Fin N × Fin N)}
    (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E) (ov : overOk D.T hi E = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) : NoneIn h c q M B := by
  obtain ⟨sp, ne⟩ := dir_ok dir h
  have c1 : -1 ≤ c := by have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
                         linarith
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
  have cong := region_linesA h es D hes h2 h3 pl (by norm_num) qp inn st one_pos tr hE hB hM (p := prodT D.T) (fun _ _ => rfl) (del' := 0) (by norm_num) c1
    (by norm_num at ch ⊢; exact ch) sp ne (fun i j k => by rw [con] at k; cases k)
    (fun W hW nW => by
      have k := abs_le.mp (nW.1 e he)
      have := (hW.lift h c1).2 _ _ ne'
      linarith [k.1]) Z hZ near
  have sY := (CongruentL.sepL cong.symm hZ).lift h c1
  have k := abs_le.mp (gr_sound ne sY.1 e.1 e.2)
  have := sY.2 _ _ ne'
  unfold prodT at big
  linarith [k.1]

end Lines.LocK
#print axioms Lines.LocK.none_cell

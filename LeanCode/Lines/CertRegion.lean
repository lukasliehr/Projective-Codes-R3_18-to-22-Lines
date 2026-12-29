import Lines.CertPairCap
import Lines.CertPassQ

/-! # The end of a tree in a region with own bounds for every edge

`NearR`: every edge of the reference has its own lower bound, and some edges an own upper bound, for the difference of the inner products. If passes (`Lines/CertPassQ.lean`) lead from this region
into the small neighbourhood of the local theorem, or to an empty interval, all lines in the region are congruent to the reference (`region`). `ends_region`: a tree whose exits lie in the region. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

/-- the bounds of an edge `a b`: the inner product is at least that of the reference minus `lo / q` (`lo` may be negative); if `up`, at most that of the reference plus `hi / q` -/
structure Rg (N : ℕ) where
  a : Fin N
  b : Fin N
  lo : ℤ
  up : Bool
  hi : ℕ

/-- `Y` lies in the region -/
def NearR {N : ℕ} (B : List (Rg N)) (q : ℕ) (M : List (Triple N)) (p : Fin N → Fin N → ℝ) (Y : Fin N → V) : Prop :=
  (∀ r ∈ B, -((r.lo : ℝ) / q) ≤ ⟪Y r.a, Y r.b⟫ - p r.a r.b ∧ (r.up = true → ⟪Y r.a, Y r.b⟫ - p r.a r.b ≤ (r.hi : ℝ) / q)) ∧
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)

/-- the difference is at least `-lo / q`: the lower end `a` of the start state is right (`61 / 10 ^ 12`: the error of the table) -/
def loOk (lo : Int) (q : Nat) (a : Int) : Bool := le (a * (q * e12)) (-(lo * e12 + 61 * q) * sc)

theorem loOk_sound {lo a : ℤ} {q : ℕ} (hq : 0 < q) (h : loOk lo q a = true) {r : ℝ} (k : -((lo : ℝ) / q) - 61 / 10 ^ 12 ≤ r) : (a : ℝ) ≤ r * u := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have e : (-((lo : ℝ) / q) - 61 / 10 ^ 12) * (q * 1000000000000) = -(lo * 1000000000000 + 61 * q) := by field_simp; ring
  unfold loOk e12 sc at h
  rw [le_iff] at h
  have a' : (a : ℝ) * (q * 1000000000000) ≤ -(lo * 1000000000000 + 61 * q) * 4294967296 := by exact_mod_cast h
  have w : (0:ℝ) < q * 1000000000000 := by positivity
  unfold u
  refine le_of_mul_le_mul_right (a'.trans ?_) w
  rw [← e]
  nlinarith [mul_le_mul_of_nonneg_right k w.le]

/-- the start state contains the region; without `up` the upper end comes from the bound `ch / cd` of all inner products -/
def rgOk {N : ℕ} (D : Inst) (q : ℕ) (ch cd : Int) (B : List (Rg N)) : List (Nat × Nat) → List Iv → Bool
  | [], [] => true
  | e :: l, d :: k => (B.any fun r => Nat.beq r.a.1 e.1 && Nat.beq r.b.1 e.2 && !(Nat.beq e.1 e.2) && loOk r.lo q d.lo
      && ((r.up && shiftOk r.hi q false ⟨-d.hi, d.hi⟩) || startCap ch cd (gr D.T e.1 e.2) d)) && rgOk D q ch cd B l k
  | _, _ => false

/-- the region lies in the neighbourhood `D.p / D.q`; only the edges `D.Dg` may gain more -/
def rgIn {N : ℕ} (D : Inst) (q : ℕ) (ch cd : Int) (B : List (Rg N)) : Bool :=
  capsOk D ch cd && B.all fun r => !(Nat.beq r.a.1 r.b.1) && le (r.lo * D.q) (D.p * q)
    && (has r.a.1 r.b.1 D.Dg || (r.up && Nat.ble (r.hi * D.q) (D.p * q)) || le ((ch * (e12 * e12) - gr D.T r.a.1 r.b.1 * cd) * D.q) (D.p * (cd * (e12 * e12))))

variable {D : Inst}

theorem rg_uniform (q0 : 0 < D.q) {Y : Fin D.N → V} {c : ℝ} {q : ℕ} (qp : 0 < q) (hY : Sep c Y) {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) {B : List (Rg D.N)} (h : rgIn D q hc hd B = true)
    (K : ∀ r ∈ B, -((r.lo : ℝ) / q) ≤ ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ∧ (r.up = true → ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (r.hi : ℝ) / q)) :
    ∀ r ∈ B, -((D.p : ℝ) / D.q) ≤ ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ∧ (has r.a.1 r.b.1 D.Dg = false → ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q) := fun r hr => by
  simp only [rgIn, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq, le_iff] at h
  obtain ⟨⟨n1, l1⟩, u1⟩ := h.2 r hr
  obtain ⟨k1, k2⟩ := K r hr
  have q1 : (0:ℝ) < D.q := by exact_mod_cast q0
  have q2 : (0:ℝ) < q := by exact_mod_cast qp
  have d1 : (0:ℝ) < hd := by exact_mod_cast d0
  have w (z : ℕ) (hz : z * D.q ≤ D.p * q) : (z : ℝ) / q ≤ (D.p : ℝ) / D.q := by rw [div_le_div_iff₀ q2 q1]; exact_mod_cast hz
  have l2 : ((r.lo : ℤ) : ℝ) / q ≤ (D.p : ℝ) / D.q := by rw [div_le_div_iff₀ q2 q1]; exact_mod_cast l1
  refine ⟨by linarith, fun hD => ?_⟩
  rcases u1 with (u | ⟨u, v⟩) | v
  · rw [hD] at u; cases u
  · exact (k2 u).trans (w _ v)
  · have ne : r.a ≠ r.b := by intro e; rw [e] at n1; simp at n1
    have k' : ((hc : ℝ) * (1000000000000 * 1000000000000) - gr D.T r.a r.b * hd) * D.q ≤ D.p * (hd * (1000000000000 * 1000000000000)) := by unfold e12 at v; exact_mod_cast v
    have s := (hY.2 _ _ ne).trans cu
    have e2 : (hc : ℝ) / hd - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (D.p : ℝ) / D.q := by
      rw [div_sub_div _ _ d1.ne' (by positivity), div_le_div_iff₀ (by positivity) q1]; linarith
    linarith

/-- the start state is right -/
theorem rg_start {q : ℕ} (qp : 0 < q) {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) {c : ℝ} (hY : Sep c Y) {B : List (Rg D.N)}
    (K : ∀ r ∈ B, -((r.lo : ℝ) / q) ≤ ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ∧ (r.up = true → ⟪Y r.a, Y r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (r.hi : ℝ) / q))
    {hc hd : ℤ} (d0 : 0 < hd) (cu : c ≤ (hc : ℝ) / hd) : ∀ {R : List (ℕ × ℕ)} {s : List Iv}, rgOk D q hc hd B R s = true → Rt (ex X) (ex Y) R s
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [rgOk] at h
  | _ :: _, [], h => by simp [rgOk] at h
  | e :: l, d :: k, h => by
    simp only [rgOk, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨⟨r, hr, ⟨⟨⟨⟨ha, hb⟩, h2⟩, h3⟩, h4⟩⟩, h5⟩ := h
    refine .cons ?_ (rg_start qp hX hT hY K d0 cu h5)
    obtain ⟨w1, w2⟩ := K r hr
    have ne : r.a ≠ r.b := by
      intro e'
      rw [← ha, ← hb, e'] at h2
      simp at h2
    rw [← ha, ← hb] at h4 ⊢
    have g := gr_sound hT hX r.a r.b
    have g' := abs_le.mp g
    unfold Loc.K.del Loc.K.ip
    rw [ex_val, ex_val, ex_val, ex_val]
    constructor
    · exact loOk_sound qp h3 (by linarith [g'.1, g'.2])
    · rcases h4 with ⟨h4, h6⟩ | h4
      · have p0 : (0:ℝ) ≤ (r.hi : ℝ) / q := by positivity
        have m := (shift_sound qp h6 (r := max (⟪Y r.a, Y r.b⟫ - ⟪X r.a, X r.b⟫) 0) (abs_le.mpr ⟨le_trans (by linarith) (le_max_right _ _), max_le (by linarith [w2 h4, g'.1, g'.2]) (by linarith)⟩) (by simp)).2
        exact (mul_le_mul_of_nonneg_right (le_max_left _ _) u_pos.le).trans m
      · exact startCap_sound d0 h4 ((hY.2 _ _ ne).trans cu) g

/-- a state with an empty interval is impossible -/
theorem void_false {X Y : ℕ → V} : ∀ {R : List (ℕ × ℕ)} {t : List Iv}, Rt X Y R t → void t = true → False
  | _, _, .nil, h => by simp [void] at h
  | _, _, .cons (b := d) a l, h => by
    unfold void at h
    split at h
    · rename_i q
      have q' : (d.hi : ℝ) < d.lo := by exact_mod_cast lt_iff.mp q
      linarith [a.1, a.2]
    · exact void_false l h

/-- a tree of passes: every branch ends in the neighbourhood `p / q` or in a state with an empty interval -/
inductive Tree (n m : ℕ) (es : List (Tm × Tm)) (p q : ℕ) : List Iv → Prop
  | near {a : List Iv} (h : finB p q a = true) : Tree n m es p q a
  | dead {a : List Iv} (h : void a = true) : Tree n m es p q a
  | step {a b : List Iv} (P : Ps.Pass) (h : stepQ n m es a b P = true) (r : Tree n m es p q b) : Tree n m es p q a
  | split {a : List Iv} (x : ℕ) (v : Int) (l : Tree n m es p q (cutAt true v x a)) (r : Tree n m es p q (cutAt false v x a)) : Tree n m es p q a

theorem cut_sound {X Y : ℕ → V} (v : Int) : ∀ {R : List (ℕ × ℕ)} {t : List Iv} (x : ℕ), Rt X Y R t → Rt X Y R (cutAt true v x t) ∨ Rt X Y R (cutAt false v x t)
  | _, _, x, .nil => by left; cases x <;> exact .nil
  | _, _, 0, .cons a l => by
    rcases le_total (Loc.K.del X Y _ _ * u) (v : ℝ) with q | q
    · exact .inl (.cons ⟨a.1, q⟩ l)
    · exact .inr (.cons ⟨q, a.2⟩ l)
  | _, _, x + 1, .cons a l => (cut_sound v x l).imp (.cons a) (.cons a)

theorem Tree.sound {n0 n1 m : ℕ} {es : List (Tm × Tm)} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}
    (c : BaseW n1 (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M ch cl) (p : Two Con X Y (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M) (q : Mates n0 Con X Y (edgesT 0 es))
    (a : Anti n0 X Y) (pl : ∀ e ∈ es, tmOk n0 (reps es) e.1 = true ∧ tmOk n0 (reps es) e.2 = true) (idx : es.map (fun e => e.1.ix) = List.range (reps es).length)
    {p' q' : ℕ} {s : List Iv} (h : Tree n0 m es p' q' s) (r : Rt X Y (reps es) s) : ∃ t, finB p' q' t = true ∧ Rt X Y (reps es) t := by
  induction h with
  | near h => exact ⟨_, h, r⟩
  | dead h => exact (void_false r h).elim
  | step P h _ ih => exact ih (stepQ_sound c p q a pl idx h r)
  | split x v _ _ i1 i2 => exact (cut_sound v x r).elim i1 i2

/-- **Local uniqueness in a region.** The proof is that of `wide_lines`; only the start of the passes is the region. -/
theorem region_lines {n N : ℕ} (h : N = n + n) {m : ℕ} (es : List (Tm × Tm)) (D : Inst) (hes : D.corners = edgesT 0 es) {A : List N3} (h2 : ok2 n D A = true) (h3 : ok3 n D A = true)
    (pl : placesOk n es D.E = true) {hc hd : ℤ} (d0 : 0 < hd) {B : List (Rg N)} {q : ℕ} (qp : 0 < q) (inn : rgIn D q hc hd B = true) {s : List Iv} (st : rgOk D q hc hd B (reps es) s = true) 
    {p' q' : ℕ} (q0' : 0 < q') (tr : Tree n m es p' q' s)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del' : ℝ} (hdel' : del' = (p' : ℝ) / q')
    {c : ℝ} (hc1 : -1 ≤ c) (cu : c ≤ (hc : ℝ) / hd) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (old : SUniqueL h c X E M p del') :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M p (lift h Z) → CongruentL Z X := by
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
  have n1' : ∀ r ∈ B, -((r.lo : ℝ) / q) ≤ ⟪lift h Z r.a, lift h Z r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ∧ (r.up = true → ⟪lift h Z r.a, lift h Z r.b⟫ - (gr D.T r.a r.b : ℝ) / 10 ^ 24 ≤ (r.hi : ℝ) / q) :=
    fun r hr => by rw [← hp]; exact n1 r hr
  have uni := rg_uniform q0 qp sZ d0 cu inn n1'
  obtain ⟨K, _⟩ := kn_of_near (E := E) (U := E.filter fun e => !(has e.1.1 e.2.1 D.Dg)) q0 sZ d0 cu (cap := by simp only [rgIn, Bool.and_eq_true] at inn; exact inn.1) hE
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
      obtain ⟨t, fin, r⟩ : ∃ t, finB p' q' t = true ∧ Rt (ex (N := D.N) (lift h X)) (ex (N := D.N) (lift h Z)) (reps es) t := Tree.sound c' pr.two mt a pl idx tr (rg_start qp (lift_sphere h hX) hT sZ n1' d0 cu st)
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

/-- **All lines in the region are congruent to the reference.** -/
theorem _root_.Lines.RefL.region {n N : ℕ} {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h D.T D.C lo hi c X) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (hd : difOk D.C = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgIn D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOk D q hi (10 ^ 15) B (reps es) s = true) {p' q' : ℕ} (q0 : 0 < q')
    (tr : Tree n m es p' q' s) {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) {del' : ℝ} (old : SUniqueL h c X E M (prodT D.T) del') (hdel' : del' = (p' : ℝ) / q') :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodT D.T) (lift h Z) → CongruentL Z X :=
  region_lines h es D hes h2 h3 pl (by norm_num) qp inn st q0 tr hE hB hM (fun _ _ => rfl) hdel'
    (by have := r.lo; have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
        linarith) (by have := r.hi; norm_num at this ⊢; exact this) r.sph r.near
    (fun i j m => ⟨r.con i j m, fun e => by
      have := List.all_eq_true.mp hd _ m
      simp [e] at this⟩) old

end Lines.LocK

namespace Lines.Pair
open Tammes Tammes.CertK Lines Lines.LocK
open scoped RealInnerProductSpace

/-- the field `f` of a side: all inner products are at most `tp / 10 ^ 24 + dn / dd`; `c0 = cn / cd` -/
def below (cn cd tp dn dd : ℤ) (f : ℕ) : Bool :=
  decide ((1024 * cn - (cd - cn) * ((f % 4096 : ℕ) : ℤ)) * (10 ^ 24 * dd) ≤ (tp * dd + dn * 10 ^ 24) * (1024 * cd))

theorem below_ok {cn cd tp dn dd : ℤ} {f : ℕ} (hd : 0 < cd) (hn : cn < cd) (dd0 : 0 < dd) (h : below cn cd tp dn dd f = true) {p : ℝ}
    (k : InF f (xc ((cn : ℝ) / cd) p)) : p - (tp : ℝ) / 10 ^ 24 ≤ (dn : ℝ) / dd := by
  have b := of_decide_eq_true h
  have k1 := k.1
  clear k
  generalize f % 4096 = lo at b k1
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have hn' : (0 : ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast hn
                                     linarith
  have dd' : (0 : ℝ) < dd := by exact_mod_cast dd0
  have e : xc ((cn : ℝ) / cd) p = (cn - cd * p) / (cd - cn) := by unfold xc; field_simp
  rw [e] at k1
  have k1' : (lo : ℝ) * (cd - cn) ≤ 1024 * (cn - cd * p) := by rw [← mul_div_assoc, le_div_iff₀ hn'] at k1; exact k1
  have b' : (1024 * cn - (cd - cn) * (lo : ℝ)) * (10 ^ 24 * dd) ≤ ((tp : ℝ) * dd + dn * 10 ^ 24) * (1024 * cd) := by exact_mod_cast b
  have q : (0 : ℝ) < 10 ^ 24 * dd := by positivity
  have u2 : p * (10 ^ 24 * dd) * (1024 * cd) ≤ ((tp : ℝ) * dd + dn * 10 ^ 24) * (1024 * cd) := by
    refine le_trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (?_ : 1024 * cd * p ≤ _) q.le)) b'; linarith
  have v2 := le_of_mul_le_mul_right u2 (by positivity)
  have e2 : p ≤ (tp : ℝ) / 10 ^ 24 + (dn : ℝ) / dd := by
    rw [div_add_div _ _ (by positivity) dd'.ne', le_div_iff₀ q]; linarith
  linarith

variable {n N F G : ℕ} [NeZero N] {EL : List (ℕ × ℕ)} {c0 : ℝ} (h : N = n + n)

/-- the test of an exit box: every edge of the region is an edge of the map, and its bounds hold in the box -/
def regQ (n : ℕ) (EL : List (ℕ × ℕ)) (B : List (Rg N)) (q : ℕ) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (W Z : ℕ) : Bool :=
  decide (0 < cd ∧ cn < cd ∧ 0 < q) && B.all fun r => dartQ n EL (ap n W r.a.1) (ap n W r.b.1) &&
    (above cn cd (tp r.a r.b) r.lo q (fld Z (eidQ n EL (ap n W r.a.1) (ap n W r.b.1))) && (!r.up || below cn cd (tp r.a r.b) r.hi q (fld Z (eidQ n EL (ap n W r.a.1) (ap n W r.b.1)))))

/-- a configuration in an exit box that passes the test is in the region -/
theorem Cfg.near_region {Z : ℕ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (C : Cfg h c0 F EL Z X s) {v w : ℕ} (iso : isoQ n F G v w = true) {B : List (Rg N)} {q : ℕ} {cn cd : ℤ}
    {tp : Fin N → Fin N → ℤ} (hc : c0 = (cn : ℝ) / cd) (e : regQ n EL B q cn cd tp w Z = true) :
    ∃ ρ : Equiv.Perm (Fin N), Comm h ρ ∧ NearR B q (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) (lift h X ∘ ρ) := by
  unfold regQ at e
  rw [Bool.and_eq_true] at e
  obtain ⟨e0, e2⟩ := e
  obtain ⟨hd, hn, dd0⟩ := of_decide_eq_true e0
  obtain ⟨T, R, g, S, Sh, Bx⟩ := C
  obtain ⟨ρ, c, h3, _, m2⟩ := isoQ_sound h iso
  have fv : ∀ x : Fin N, fin N x.1 = x := fun x => Fin.ext (Nat.mod_eq_of_lt x.2)
  have wv : ∀ x : Fin N, ρ.symm x = fin N (ap n w x.1) := fun x => by
    have := (h3 x.1 (by have := x.2; omega)).1
    rwa [fv] at this
  refine ⟨ρ.symm.trans s, c.symm.trans S.comm, fun r hr => ?_, ?_⟩
  · have k0 := List.all_eq_true.mp e2 r hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at k0
    obtain ⟨a, b1, b2⟩ := k0
    have d := dartQ_sound a
    have k := Bx _ d.lt
    rw [d.xe_eq h S.comm, ← wv, ← wv] at k
    rw [hc] at k
    have dd1 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast dd0
    have a1 := above_ok hd hn dd1 b1 k
    refine ⟨by push_cast at a1; exact a1, fun u => ?_⟩
    have a2 := below_ok hd hn dd1 (b2.resolve_left (by rw [u]; decide)) k
    push_cast at a2; exact a2
  · obtain ⟨e, he, o⟩ := S.toMetric.ori
    refine ⟨e, he, fun f hf => ?_⟩
    have k := HasT.tri (s := s) Sh (m2 f hf)
    have := o _ _ k.xu
    rw [k.a.next] at this; exact this

/-- **A tree with exits in regions around the reference `X`.** `D`: the renumberings that lead from the labels of the certificate to those of the reference, and back; `Bs`: the regions. -/
theorem ends_region (h0 : 0 ≤ c0) (h1 : c0 < 1) (m : MapQ n F EL) {Ls : List ℕ} (t : Into h c0 F EL (rootQ EL.length) Ls) {D : List (ℕ × ℕ)} (ne : D ≠ [])
    (iso : (D.all fun d => isoQ n F G d.1 d.2) = true) {Bs : List (List (Rg N))} {q : ℕ} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ}
    (e : (Ls.all fun Z => D.any fun d => Bs.any fun B => regQ n EL B q cn cd tp d.2 Z) = true) (hc : c0 = (cn : ℝ) / cd) {c : ℝ} (c1 : -1 ≤ c) (cc : c ≤ c0) {X : Fin n → V}
    (u : ∀ B ∈ Bs, ∀ Z : Fin n → V, SepL c Z → NearR B q (full h (triQ N n G)) (fun i j => (tp i j : ℝ) / 10 ^ 24) (lift h Z) → CongruentL Z X) :
    SEndL h c0 c (full h (triQ N n G)) fun Y => CongruentL Y X := fun Y T R g s sep S Sh => by
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨Z, hZ, s', C⟩ := Into.exits h h0 h1 m t (List.all_eq_true.mp iso d hd) (sep.mono cc) S Sh
  obtain ⟨d', hd', e'⟩ := List.any_eq_true.mp (List.all_eq_true.mp e Z hZ)
  obtain ⟨B, hB, e'⟩ := List.any_eq_true.mp e'
  obtain ⟨ρ, r, near⟩ := C.near_region h (List.all_eq_true.mp iso d' hd') hc e'
  rw [r.lift] at near
  exact (r.congruent Y).symm.trans (u B hB _ (sep.pull c1 r) near)
end Lines.Pair
#print axioms Lines.RefL.region
#print axioms Lines.Pair.ends_region

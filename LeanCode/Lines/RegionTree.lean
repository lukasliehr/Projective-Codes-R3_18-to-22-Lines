import Lines.CertRegionCut
import Lines.CertRegionAbs

/-! # Trees of regions: cuts, symmetries, and passes with changing references

`Goes h c X q M B`: every set of lines with coherence at most `c` whose inner products satisfy the bounds `B` is congruent to `X`. The bounds are bounds of the inner products themselves.
* `goes_cut`: the region is cut at a value of one inner product.
* `goes_sym`: a renumbering that maps the triangulation to itself carries one region into another one.
* `goes_ref`, `goes_own`: passes with the reference `X`, or with any other reference, lead from the region into the neighbourhood of the local theorem, to empty intervals, or into smaller regions `Bs`
  for which `Goes` is known. -/

noncomputable section
namespace Lines.LocK
open Tammes Tammes.Loc Tammes.Loc.K Real
open scoped RealInnerProductSpace

variable {N n : ℕ}

def Goes (h : N = n + n) (c : ℝ) (X : Fin n → V) (q : ℕ) (M : List (Triple N)) (B : List (Rg N)) : Prop :=
  ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodI fun _ _ => 0) (lift h Z) → CongruentL Z X

/-! ## cuts -/

theorem goes_cut {h : N = n + n} {c : ℝ} {X : Fin n → V} {q : ℕ} {M : List (Triple N)} {B : List (Rg N)} (a b : Fin N) (v : ℕ) (lo : Goes h c X q M (below h a b v B)) (hi : Goes h c X q M (above h a b v B)) :
    Goes h c X q M B := fun Z hZ k => by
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

/-! ## inclusion and symmetries -/

/-- the two pairs of labels have the same inner product for every set of lines -/
def samePair (h : N = n + n) (a b a' b' : Fin N) : Bool := (a == a' && b == b') || (a == b' && b == a') || (a == tau h a' && b == tau h b') || (a == tau h b' && b == tau h a')

theorem samePair_eq {h : N = n + n} {a b a' b' : Fin N} (k : samePair h a b a' b' = true) (Z : Fin n → V) : ⟪lift h Z a, lift h Z b⟫ = ⟪lift h Z a', lift h Z b'⟫ := by
  simp only [samePair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k
  rcases k with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · rfl
  · exact real_inner_comm _ _
  · rw [(lift_anti h Z).neg, (lift_anti h Z).neg, inner_neg_neg]
  · rw [(lift_anti h Z).neg, (lift_anti h Z).neg, inner_neg_neg]; exact real_inner_comm _ _

/-- `B`, renumbered by `s`, lies in `B'`; the triangulation goes to itself -/
def symQ (h : N = n + n) (s : Fin N → Fin N) (M : List (Triple N)) (B B' : List (Rg N)) : Bool :=
  (M.all fun f => M.any fun g => (s f.1 == g.1 && s f.2.1 == g.2.1 && s f.2.2 == g.2.2) || (s f.1 == g.2.1 && s f.2.1 == g.2.2 && s f.2.2 == g.1) || (s f.1 == g.2.2 && s f.2.1 == g.1 && s f.2.2 == g.2.1)) &&
  B'.all fun r' => B.any fun r => samePair h (s r'.a) (s r'.b) r.a r.b && decide (r.lo ≤ r'.lo) && (!r'.up || (r.up && decide (r.hi ≤ r'.hi)))

theorem goes_sym {h : N = n + n} {c : ℝ} (c1 : -1 ≤ c) {X : Fin n → V} {q : ℕ} (qp : 0 < q) {M : List (Triple N)} {B B' : List (Rg N)} (s : Equiv.Perm (Fin N)) (cm : Comm h s)
    (ok : symQ h s M B B' = true) (g : Goes h c X q M B') : Goes h c X q M B := fun Z hZ k => by
  have q0 : (0:ℝ) < q := by exact_mod_cast qp
  simp only [symQ, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨ok1, ok2⟩ := ok
  refine (cm.congruent Z).symm.trans (g _ (hZ.pull c1 cm) ⟨fun r' hr' => ?_, ?_⟩)
  · obtain ⟨r, hr, ⟨e, l⟩, u⟩ := ok2 r' hr'
    obtain ⟨w1, w2⟩ := k.1 r hr
    rw [← cm.lift]
    have e' := samePair_eq e Z
    simp only [Function.comp, prodI, Int.cast_zero, zero_div, sub_zero] at w1 w2 ⊢
    rw [e']
    have l' : (r.lo : ℝ) ≤ r'.lo := by exact_mod_cast l
    refine ⟨le_trans (neg_le_neg (div_le_div_of_nonneg_right l' q0.le)) w1, fun up => ?_⟩
    obtain ⟨u1, u2⟩ := u.resolve_left (by rw [up]; decide)
    have u' : (r.hi : ℝ) ≤ r'.hi := by exact_mod_cast u2
    exact (w2 u1).trans (div_le_div_of_nonneg_right u' q0.le)
  · obtain ⟨σ, hσ, o⟩ := k.2
    refine ⟨σ, hσ, fun f hf => ?_⟩
    rw [← cm.lift]
    obtain ⟨g, hg, t⟩ := ok1 f hf
    have := o g hg
    simp only [Function.comp]
    rcases t with (⟨⟨a, b⟩, d⟩ | ⟨⟨a, b⟩, d⟩) | ⟨⟨a, b⟩, d⟩ <;> rw [a, b, d]
    · exact this
    · rw [det3_rot]; exact this
    · rw [← det3_rot]; exact this

/-- the renumbering that is given by a list of labels and the list of its inverse -/
def permOf (N : ℕ) [NeZero N] (a b : List ℕ) (h1 : ∀ i : Fin N, Fin.ofNat N (b.getD (Fin.ofNat N (a.getD i 0)) 0) = i) (h2 : ∀ i : Fin N, Fin.ofNat N (a.getD (Fin.ofNat N (b.getD i 0)) 0) = i) : Equiv.Perm (Fin N) :=
  ⟨fun i => Fin.ofNat N (a.getD i 0), fun i => Fin.ofNat N (b.getD i 0), h1, h2⟩

/-! ## passes -/

/-- a tree of passes; the leaves are states with the property `Leaf`, or empty -/
inductive TreeL (n m : ℕ) (es : List (Tm × Tm)) (Leaf : List Iv → Prop) : List Iv → Prop
  | leaf {a : List Iv} (h : Leaf a) : TreeL n m es Leaf a
  | dead {a : List Iv} (h : void a = true) : TreeL n m es Leaf a
  | step {a b : List Iv} (P : Ps.Pass) (h : stepQ n m es a b P = true) (r : TreeL n m es Leaf b) : TreeL n m es Leaf a
  | split {a : List Iv} (x : ℕ) (v : Int) (l : TreeL n m es Leaf (cutAt true v x a)) (r : TreeL n m es Leaf (cutAt false v x a)) : TreeL n m es Leaf a

theorem TreeL.sound {n0 n1 m : ℕ} {es : List (Tm × Tm)} {M : List T3} {ch : List (ℕ × ℕ × List ℕ)} {cl : T3 → ℕ} {Con : ℕ → ℕ → Bool} {X Y : ℕ → V}
    (c : BaseW n1 (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M ch cl) (p : Two Con X Y (edgesT 0 es ++ (edgesT 0 es).map (mateE n0)) M) (q : Mates n0 Con X Y (edgesT 0 es))
    (a : Anti n0 X Y) (pl : ∀ e ∈ es, tmOk n0 (reps es) e.1 = true ∧ tmOk n0 (reps es) e.2 = true) (idx : es.map (fun e => e.1.ix) = List.range (reps es).length)
    {Leaf : List Iv → Prop} {s : List Iv} (h : TreeL n0 m es Leaf s) (r : Rt X Y (reps es) s) : ∃ t, Leaf t ∧ Rt X Y (reps es) t := by
  induction h with
  | leaf h => exact ⟨_, h, r⟩
  | dead h => exact (void_false r h).elim
  | step P h _ ih => exact ih (stepQ_sound c p q a pl idx h r)
  | split x v _ _ i1 i2 => exact (cut_sound v x r).elim i1 i2

/-- the state `t` (differences to the table `T`) lies in the region with the bounds `l`; the edges come in the order of the state, twice -/
def outOk (n : ℕ) (T : List (List Int)) (es : List (Tm × Tm)) (q : ℕ) (t : List Iv) : ℕ → List (Rg N) → Bool
  | _, [] => true
  | i, r :: l => (let x := i % t.length; let d := t.getD x ⟨0, 0⟩; let g := gr T r.a r.b
      placeOk n (reps es) r.a r.b x && Nat.blt x t.length && !(Nat.beq r.a.1 r.b.1) && le (-r.lo * (sc * (e12 * e12))) ((d.lo * (e12 * e12) + (g - 61 * e12) * sc) * q)
        && (!r.up || le ((d.hi * (e12 * e12) + (g + 61 * e12) * sc) * q) (r.hi * (sc * (e12 * e12))))) && outOk n T es q t (i + 1) l

theorem outOk_sound {T : List (List Int)} {es : List (Tm × Tm)} {q : ℕ} (qp : 0 < q) {t : List Iv} {Y0 Y : Fin N → V} (hY0 : ∀ i, ‖Y0 i‖ = 1) (hT : NearT T Y0) (h : N = n + n)
    (a : Anti n (ex Y0) (ex Y)) (r : Rt (ex Y0) (ex Y) (reps es) t) : ∀ {i : ℕ} {l : List (Rg N)}, outOk n T es q t i l = true →
      ∀ b ∈ l, -((b.lo : ℝ) / q) ≤ ⟪Y b.a, Y b.b⟫ - prodI (fun _ _ => 0) b.a b.b ∧ (b.up = true → ⟪Y b.a, Y b.b⟫ - prodI (fun _ _ => 0) b.a b.b ≤ (b.hi : ℝ) / q)
  | _, [], _ => fun b hb => by cases hb
  | i, b0 :: l, k => fun b hb => by
    simp only [outOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, le_iff] at k
    obtain ⟨⟨⟨⟨⟨p, xl⟩, _⟩, k1⟩, k2⟩, k3⟩ := k
    rcases List.mem_cons.mp hb with rfl | hb
    · have dx := placeOk.del a (by have := b.a.2; omega) (by have := b.b.2; omega) p
      have w := r.get _ dx.1
      rw [dx.2] at w
      unfold In Loc.K.del Loc.K.ip at w
      rw [ex_val, ex_val, ex_val, ex_val] at w
      have g := abs_le.mp (gr_sound hT hY0 b.a b.b)
      generalize t.getD (i % t.length) ⟨0, 0⟩ = d at *
      have q0 : (0:ℝ) < q := by exact_mod_cast qp
      unfold sc e12 at k1 k2
      have k1' : -(b.lo : ℝ) * (4294967296 * (1000000000000 * 1000000000000)) ≤ (d.lo * (1000000000000 * 1000000000000) + (gr T b.a b.b - 61 * 1000000000000) * 4294967296) * q := by exact_mod_cast k1
      unfold u at w
      simp only [prodI, Int.cast_zero, zero_div, sub_zero]
      refine ⟨?_, fun up => ?_⟩
      · have : (d.lo : ℝ) / 4294967296 + (gr T b.a b.b : ℝ) / 10 ^ 24 - 61 / 10 ^ 12 ≤ ⟪Y b.a, Y b.b⟫ := by
          have : (d.lo : ℝ) / 4294967296 ≤ ⟪Y b.a, Y b.b⟫ - ⟪Y0 b.a, Y0 b.b⟫ := by rw [div_le_iff₀ (by norm_num)]; exact w.1
          linarith [g.1]
        refine le_trans ?_ this
        rw [← neg_div, div_le_iff₀ q0]
        have e : ((d.lo : ℝ) / 4294967296 + (gr T b.a b.b : ℝ) / 10 ^ 24 - 61 / 10 ^ 12) * q * (4294967296 * (1000000000000 * 1000000000000))
            = (d.lo * (1000000000000 * 1000000000000) + (gr T b.a b.b - 61 * 1000000000000) * 4294967296) * q := by ring
        rw [← e] at k1'
        exact le_of_mul_le_mul_right k1' (by norm_num)
      · have k2 := k2.resolve_left (by rw [up]; decide)
        have k2' : ((d.hi : ℝ) * (1000000000000 * 1000000000000) + (gr T b.a b.b + 61 * 1000000000000) * 4294967296) * q ≤ b.hi * (4294967296 * (1000000000000 * 1000000000000)) := by exact_mod_cast k2
        have : ⟪Y b.a, Y b.b⟫ ≤ (d.hi : ℝ) / 4294967296 + (gr T b.a b.b : ℝ) / 10 ^ 24 + 61 / 10 ^ 12 := by
          have : ⟪Y b.a, Y b.b⟫ - ⟪Y0 b.a, Y0 b.b⟫ ≤ (d.hi : ℝ) / 4294967296 := by rw [le_div_iff₀ (by norm_num)]; exact w.2
          linarith [g.2]
        refine this.trans ?_
        rw [le_div_iff₀ q0]
        have e : ((d.hi : ℝ) / 4294967296 + (gr T b.a b.b : ℝ) / 10 ^ 24 + 61 / 10 ^ 12) * q * (4294967296 * (1000000000000 * 1000000000000))
            = (d.hi * (1000000000000 * 1000000000000) + (gr T b.a b.b + 61 * 1000000000000) * 4294967296) * q := by ring
        rw [← e] at k2'
        exact le_of_mul_le_mul_right k2' (by norm_num)
    · exact outOk_sound qp hY0 hT h a r k3 b hb

/-- **A cell**: lines in the region are congruent to the reference `X`, or a leaf of the tree of passes contains them. -/
theorem cell_lines {n N : ℕ} (h : N = n + n) {m : ℕ} (es : List (Tm × Tm)) (D : Inst) (hes : D.corners = edgesT 0 es) {A : List N3} (h2 : ok2 n D A = true) (h3 : ok3 n D A = true)
    (pl : placesOk n es D.E = true) {hc hd : ℤ} (d0 : 0 < hd) {B : List (Rg N)} {q : ℕ} (qp : 0 < q) (inn : rgInA D q hc hd B = true) {s : List Iv} (st : rgOkA D q hc hd B (reps es) s = true)
    {Leaf : List Iv → Prop} (tr : TreeL n m es Leaf s)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {c : ℝ} (hc1 : -1 ≤ c) (cu : c ≤ (hc : ℝ) / hd) {X : Fin n → V} (hX : OnSphere X) (hT : NearT D.T (lift h X))
    (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪lift h X i, lift h X j⟫ = c ∧ i ≠ j) (Z : Fin n → V) (hZ : SepL c Z) (near : NearR B q M (prodI fun _ _ => 0) (lift h Z)) :
    CongruentL Z X ∨ ∃ t, Leaf t ∧ Anti n (ex (lift h X)) (ex (lift h Z)) ∧ Rt (ex (lift h X)) (ex (lift h Z)) (reps es) t := by
  have ok2' := h2
  simp only [ok2, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok2'
  have eN : D.N = N := ok2'.1.1.1.1.1.trans h.symm
  have q0 : 0 < D.q := ok2'.1.2
  clear ok2'
  subst eN
  by_cases small : ∃ t, Leaf t ∧ Anti n (ex (lift h X)) (ex (lift h Z)) ∧ Rt (ex (lift h X)) (ex (lift h Z)) (reps es) t
  · exact Or.inr small
  left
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
      obtain ⟨t, l, r⟩ := TreeL.sound c' pr.two mt a pl idx tr (rgA_start qp (lift_sphere h hX) hT sZ n1 d0 cu st)
      exact ⟨t, l, a, r⟩) small
  refine ⟨R, Equiv.refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => ?_⟩
  have := hR ⟨i, by have := i.2; show (i : ℕ) < D.N; omega⟩
  simp only [lift, i.2, dif_pos] at this
  simpa using this

/-- the leaves of a cell: a state in the neighbourhood `p / q` of the local theorem, or in one of the regions `Bs` -/
def leafQ (n p' q' : ℕ) (T : List (List Int)) (es : List (Tm × Tm)) (q : ℕ) (Bs : List (List (Rg N))) (t : List Iv) : Prop := finB p' q' t = true ∨ ∃ B ∈ Bs, outOk n T es q t 0 B = true
/-- the leaves of a cell whose reference is not `X` -/
def leafO (n : ℕ) (T : List (List Int)) (es : List (Tm × Tm)) (q : ℕ) (Bs : List (List (Rg N))) (t : List Iv) : Prop := ∃ B ∈ Bs, outOk n T es q t 0 B = true

/-- **A cell with the reference `X`** -/
theorem goes_ref {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} {X : Fin n → V} (r : RefL h D.T D.C lo hi c X) {m : ℕ} {es : List (Tm × Tm)}
    (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (hd : difOk D.C = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgInA D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) B (reps es) s = true) {p' q' : ℕ} (q0' : 0 < q') {Bs : List (List (Rg N))}
    (tr : TreeL n m es (leafQ n p' q' D.T es q Bs) s) {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) {del' : ℝ} (old : SUniqueL h c X E M (prodT D.T) del') (hdel' : del' = (p' : ℝ) / q')
    (go : ∀ B' ∈ Bs, Goes h c X q M B') : Goes h c X q M B := fun Z hZ near => by
  have c1 : -1 ≤ c := by
    have := r.lo; have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
    linarith
  rcases cell_lines h es D hes h2 h3 pl (by norm_num) qp inn st tr hE hB hM c1 (by have := r.hi; norm_num at this ⊢; exact this) r.sph r.near
    (fun i j m => ⟨r.con i j m, fun e => by have := List.all_eq_true.mp hd _ m; simp [e] at this⟩) Z hZ near with g | ⟨t, l | ⟨B', hB', o⟩, a, w⟩
  · exact g
  · refine old Z hZ ⟨fun e he => ?_, near.2⟩
    have cov := pl
    simp only [placesOk, Bool.and_eq_true, all_iff, decide_eq_true_eq, List.any_eq_true, List.mem_range] at cov
    have mem : ((e.1 : ℕ), (e.2 : ℕ)) ∈ D.E := by rw [← hE]; exact List.mem_map.mpr ⟨e, he, rfl⟩
    obtain ⟨x, hx, px⟩ := cov.2 _ mem
    have dx := placeOk.del a (by have := e.1.2; omega) (by have := e.2.2; omega) px
    have w := w.get x hx
    have hx' : x < t.length := by rw [← List.Forall₂.length_eq (by assumption)]; exact hx
    have b := finB_sound l (d := t.getD x ⟨0, 0⟩) (by rw [List.getD_eq_getElem _ _ hx']; exact List.getElem_mem hx')
    rw [dx.2] at w
    unfold In Loc.K.del Loc.K.ip at w
    rw [ex_val, ex_val, ex_val, ex_val] at w
    rw [hdel']
    exact fin_arith (by exact_mod_cast q0') b.1 b.2 w.1 w.2 (gr_sound r.near (lift_sphere h r.sph) e.1 e.2)
  · exact go B' hB' Z hZ ⟨outOk_sound qp (lift_sphere h r.sph) r.near h a w o, near.2⟩

/-- **A cell with another reference** -/
theorem goes_own {h : N = n + n} {D : Inst} {A : List N3} {lo hi : ℕ} {c : ℝ} (cl : (lo : ℝ) / 10 ^ 15 ≤ c) (ch : c ≤ (hi : ℝ) / 10 ^ 15) {X : Fin n → V} (dir : dirOk n D.T = true) (con : D.C = [])
    {m : ℕ} {es : List (Tm × Tm)} (hes : D.corners = edgesT 0 es) (h2 : ok2 n D A = true) (h3 : ok3 n D A = true) (pl : placesOk n es D.E = true) {B : List (Rg N)} {q : ℕ} (qp : 0 < q)
    (inn : rgInA D q hi (10 ^ 15) B = true) {s : List Iv} (st : rgOkA D q hi (10 ^ 15) B (reps es) s = true) {Bs : List (List (Rg N))}
    (tr : TreeL n m es (leafO n D.T es q Bs) s) {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E) (hB : (B.map fun r => (r.a, r.b)) = E) (ov : overOk D.T hi E = true)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    (go : ∀ B' ∈ Bs, Goes h c X q M B') : Goes h c X q M B := fun Z hZ near => by
  obtain ⟨sp, ne⟩ := dir_ok dir h
  have c1 : -1 ≤ c := by
    have : (0:ℝ) ≤ (lo : ℝ) / 10 ^ 15 := by positivity
    linarith
  rcases cell_lines h es D hes h2 h3 pl (by norm_num) qp inn st tr hE hB hM c1 (by norm_num at ch ⊢; exact ch) sp ne (fun i j k => by rw [con] at k; cases k) Z hZ near with g | ⟨t, ⟨B', hB', o⟩, a, w⟩
  · exfalso
    obtain ⟨e, he, o⟩ := List.any_eq_true.mp ov
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at o
    obtain ⟨o1, o2⟩ := o
    have ne' : e.1 ≠ e.2 := by intro q; rw [q] at o1; simp at o1
    have big : c + 61 / 10 ^ 12 < prodT D.T e.1 e.2 := by
      unfold prodT
      have o2' : (hi : ℝ) * 10 ^ 9 + 61 * 10 ^ 12 < gr D.T e.1 e.2 := by exact_mod_cast o2
      rw [lt_div_iff₀ (by positivity)]
      have : c * 10 ^ 15 ≤ hi := by rw [← le_div_iff₀ (by positivity)]; exact ch
      nlinarith
    have sY := (CongruentL.sepL g.symm hZ).lift h c1
    have k := abs_le.mp (gr_sound ne sY.1 e.1 e.2)
    have := sY.2 _ _ ne'
    unfold prodT at big
    linarith [k.1]
  · exact go B' hB' Z hZ ⟨outOk_sound qp (lift_sphere h sp) ne h a w o, near.2⟩

/-- the whole region, given relative to the table `T` of the best configuration -/
theorem goes_root {h : N = n + n} {c : ℝ} {X : Fin n → V} {q : ℕ} {M : List (Triple N)} {T : List (List Int)} {B B' : List (Rg N)} (qp : 0 < q) (e : Goes h c X q M B') (m : mvI (fun i j => gr T i j) (fun _ _ => 0) q B B' = true) :
    ∀ Z : Fin n → V, SepL c Z → NearR B q M (prodT T) (lift h Z) → CongruentL Z X := fun Z hZ k => e Z hZ (NearR.moveI (t := fun i j => gr T i j) qp m k)

end Lines.LocK
#print axioms Lines.LocK.goes_cut
#print axioms Lines.LocK.goes_sym
#print axioms Lines.LocK.goes_ref
#print axioms Lines.LocK.goes_own
#print axioms Lines.LocK.goes_root

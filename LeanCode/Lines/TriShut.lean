import Lines.TriGoes
import Lines.RegionMk

/-! # Boxes of products and `Goes`

`Shut h c Q M G Eh B C`: the lines `Z` with coherence at most `c`, the orientation of the map and the property `Q`, whose products lie in the box `B` (and satisfy the angle sums), have the property `C Z`.
* `shut_walk`: from the walk of a tree of states; the leaves are other boxes with `Shut`.
* `shut_goes`: from a region with `Goes`; `shut_unique`: from the local theorem.
* `Shut.use`: a box with `fourOk` (the angle sums are shown here, once); `goes_of_shut`: the form that the certificates use. -/

noncomputable section
namespace Lines.TriS
open Tammes Tammes.Loc Tammes.Loc.K Lines.LocK Set Real
open scoped RealInnerProductSpace

variable {N n : ℕ}

/-- the labels of the edges as numbers -/
def lb (E : List (Fin N × Fin N)) : List (ℕ × ℕ) := E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))
def t3 (f : Triple N) : T3 := ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))

/-- the products of the lines `Z` on the edges `Eh` -/
def xs (h : N = n + n) (Eh : List (Fin N × Fin N)) (Z : Fin n → V) (e : ℕ) : ℝ := Tammes.Loc.K.ip (ex (lift h Z)) ((lb Eh).getD e (0, 0)).1 ((lb Eh).getD e (0, 0)).2

theorem xs_get (h : N = n + n) {Eh : List (Fin N × Fin N)} (Z : Fin n → V) {e : ℕ} (he : e < Eh.length) : xs h Eh Z e = ⟪lift h Z Eh[e].1, lift h Z Eh[e].2⟫ := by
  unfold xs lb Tammes.Loc.K.ip
  rw [List.getD_eq_getElem _ _ (by simpa using he), List.getElem_map, ex_val, ex_val]

/-- all triples have the same orientation -/
def Ori (M : List (Triple N)) (Y : Fin N → V) : Prop := ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)

def Shut (h : N = n + n) (c : ℝ) (Q : (Fin n → V) → Prop) (M : List (Triple N)) (G : Geo) (Eh : List (Fin N × Fin N)) (B : List Iv) (C : (Fin n → V) → Prop) : Prop :=
  ∀ Z : Fin n → V, SepL c Z → Q Z → Ori M (lift h Z) → SysG G (xs h Eh Z) → InB B (xs h Eh Z) → C Z

section
variable {h : N = n + n} {c : ℝ} {Q C : (Fin n → V) → Prop} {M : List (Triple N)} {G : Geo} {Eh : List (Fin N × Fin N)}

theorem Shut.sub {A B : List Iv} (s : Shut h c Q M G Eh A C) (k : sub A B = true) : Shut h c Q M G Eh B C := fun Z a b o y x => s Z a b o y (sub_sound k x)

/-- **From the walk of a tree of states**, for any step `run` -/
theorem shut_walkW {run : Stp → List Iv → (List Iv → Bool) → Bool} {qs : List Quad} {regs : List (List Iv)} {t : Nd} {B : List Iv} (step : ∀ x, SysG G x → StepOk G.E run x)
    (qm : quadOk G.E qs = true) (cuts : ∀ Z, SepL c Z → Q Z → Ori M (lift h Z) → ∀ q ∈ qs, CutQ (xs h Eh Z) q) (known : ∀ A ∈ regs, Shut h c Q M G Eh A C) (len : Nat.beq B.length G.E = true)
    (ok : walkW run qs regs t B = true) : Shut h c Q M G Eh B C := fun Z a b o y x =>
  walkW_sound (step _ y) qm (cuts Z a b o) (fun A hA _ => known A hA Z a b o y) t ok (Nat.eq_of_beq_eq_true len) x

/-- with the step of the program -/
theorem shut_walk {tab : List Rf} {qs : List Quad} {regs : List (List Iv)} {t : Nd} {B : List Iv} (step : ∀ x, SysG G x → StepOk G.E (Stp.run G tab) x) (qm : quadOk G.E qs = true)
    (cuts : ∀ Z, SepL c Z → Q Z → Ori M (lift h Z) → ∀ q ∈ qs, CutQ (xs h Eh Z) q) (known : ∀ A ∈ regs, Shut h c Q M G Eh A C) (len : Nat.beq B.length G.E = true)
    (ok : walk G tab qs regs t B = true) : Shut h c Q M G Eh B C := shut_walkW step qm cuts known len ok

/-! ## known regions as leaves -/

theorem regOk_sound {q : ℕ} (q0 : 0 < q) : ∀ {b : List (ℤ × Option ℕ)} {st : List Iv}, regOk q b st = true → b.length = st.length ∧ ∀ {x : ℕ → ℝ}, InB st x →
    ∀ i (hi : i < b.length), -((b[i].1 : ℝ) / q) ≤ x i ∧ (b[i].2.isSome = true → x i ≤ ((b[i].2.getD 0 : ℕ) : ℝ) / q)
  | [], [], _ => ⟨rfl, fun _ i hi => by simp at hi⟩
  | [], _ :: _, k => by simp [regOk] at k
  | _ :: _, [], k => by simp [regOk] at k
  | r :: b, d :: st, k => by
    simp only [regOk, Bool.and_eq_true] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    obtain ⟨len, ih⟩ := regOk_sound q0 k3
    refine ⟨by simp [len], fun {x} hx i hi => ?_⟩
    have q0' : (0:ℝ) < q := by exact_mod_cast q0
    cases i with
    | succ i =>
      have := ih (x := fun i => x (i + 1)) (fun i hi => by simpa using hx (i + 1) (by simpa using hi)) i (by simpa using hi)
      simpa using this
    | zero =>
      have h0 := hx 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have d0 : (0:ℝ) ≤ d.lo := Nat.cast_nonneg _
      obtain ⟨r1, r2⟩ := r
      simp only [List.getElem_cons_zero]
      constructor
      · cases r1 with
        | ofNat m =>
          have : (0:ℝ) ≤ ((Int.ofNat m : ℤ) : ℝ) / q := by
            have : (0:ℝ) ≤ ((Int.ofNat m : ℤ) : ℝ) := by rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact Nat.cast_nonneg m
            positivity
          nlinarith [h0.1]
        | negSucc m =>
          simp only [Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at k1
          have k1' : (1073741824:ℝ) * (m + 1) ≤ d.lo * q := by exact_mod_cast k1
          rw [Int.cast_negSucc, neg_div, neg_neg, div_le_iff₀ q0']
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right h0.1 q0'.le]
      · intro s
        cases r2 with
        | none => simp at s
        | some m =>
          simp only [Nat.ble_eq, Nat.mul_eq] at k2
          have k2' : (d.hi : ℝ) * q ≤ 1073741824 * m := by exact_mod_cast k2
          simp only [Option.getD_some]
          rw [le_div_iff₀ q0']
          nlinarith [mul_le_mul_of_nonneg_right h0.2 q0'.le]

/-- the edges `Eh` and their antipodes -/
def both (h : N = n + n) (Eh : List (Fin N × Fin N)) : List (Fin N × Fin N) := Eh ++ Eh.map fun e => (tau h e.1, tau h e.2)

theorem ip_tau (h : N = n + n) (Z : Fin n → V) (a b : Fin N) : ⟪lift h Z (tau h a), lift h Z (tau h b)⟫ = ⟪lift h Z a, lift h Z b⟫ := by rw [(lift_anti h Z).neg, (lift_anti h Z).neg, inner_neg_neg]

/-- the regions of `mkReg`, entry by entry -/
theorem mem_mkReg {b : List (ℤ × Option ℕ)} (len : b.length = Eh.length) (Z : Fin n → V) {r : Rg N} (hr : r ∈ mkReg (both h Eh) b) :
    ∃ i, ∃ hi : i < b.length, ⟪lift h Z r.a, lift h Z r.b⟫ = xs h Eh Z i ∧ r.lo = b[i].1 ∧ r.up = b[i].2.isSome ∧ r.hi = b[i].2.getD 0 := by
  have e : (both h Eh).zip (b ++ b) = Eh.zip b ++ (Eh.map fun e => (tau h e.1, tau h e.2)).zip b := List.zip_append len.symm
  unfold mkReg at hr
  rw [e, List.map_append, List.mem_append] at hr
  rcases hr with hr | hr
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have i1 : i < Eh.length := by simp at hi; omega
    refine ⟨i, by omega, ?_, ?_, ?_, ?_⟩ <;> simp [xs_get h Z i1]
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have i1 : i < Eh.length := by simp at hi; omega
    refine ⟨i, by omega, ?_, ?_, ?_, ?_⟩ <;> simp [xs_get h Z i1, ip_tau]

/-- **a region that is known by another method** (a cell, a renumbered region) -/
theorem shut_goes {X : Fin n → V} {q : ℕ} (q0 : 0 < q) {b : List (ℤ × Option ℕ)} (g : Goes h c X q M (mkReg (both h Eh) b)) {B : List Iv} (ok : regOk q b B = true) (len : Nat.beq B.length Eh.length = true) :
    Shut h c Q M G Eh B fun Z => CongruentL Z X := fun Z a _ o _ x => by
  obtain ⟨l, k⟩ := regOk_sound q0 ok
  refine g Z a ⟨fun r hr => ?_, o⟩
  obtain ⟨i, hi, e1, e2, e3, e4⟩ := mem_mkReg (l.trans (Nat.eq_of_beq_eq_true len)) Z hr
  have := k x i hi
  simp only [prodI, Int.cast_zero, zero_div, sub_zero]
  rw [e1, e2, e3, e4]; exact this

/-- the box lies in the neighbourhood `p / q` of the table `T`; `E`: the edges in the order of the box -/
def uniOk (T : List (List Int)) (p q : ℕ) : List (Fin N × Fin N) → List Iv → Bool
  | [], _ => true
  | e :: E, d :: B => Tammes.Loc.K.le ((gr T e.1 e.2 * q - p * 1000000000000000000000000) * 1073741824) (d.lo * (q * 1000000000000000000000000))
      && Tammes.Loc.K.le (d.hi * (q * 1000000000000000000000000)) ((gr T e.1 e.2 * q + p * 1000000000000000000000000) * 1073741824) && uniOk T p q E B
  | _ :: _, [] => false

theorem uniOk_sound {T : List (List Int)} {p q : ℕ} (q0 : 0 < q) : ∀ {E : List (Fin N × Fin N)} {B : List Iv}, uniOk T p q E B = true → ∀ {x : ℕ → ℝ}, InB B x →
    ∀ i (hi : i < E.length), |x i - prodT T E[i].1 E[i].2| ≤ (p : ℝ) / q
  | [], _, _, _, _, i, hi => by simp at hi
  | _ :: _, [], k, _, _, _, _ => by simp [uniOk] at k
  | e :: E, d :: B, k, x, hx, i, hi => by
    simp only [uniOk, Bool.and_eq_true, le_iff] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    cases i with
    | succ i => simpa using uniOk_sound q0 k3 (x := fun i => x (i + 1)) (fun i hi => by simpa using hx (i + 1) (by simpa using hi)) i (by simpa using hi)
    | zero =>
      have h0 := hx 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have q0' : (0:ℝ) < q := by exact_mod_cast q0
      have k1' : ((gr T e.1 e.2 : ℝ) * q - p * 1000000000000000000000000) * 1073741824 ≤ d.lo * (q * 1000000000000000000000000) := by exact_mod_cast k1
      have k2' : (d.hi : ℝ) * (q * 1000000000000000000000000) ≤ ((gr T e.1 e.2 : ℝ) * q + p * 1000000000000000000000000) * 1073741824 := by exact_mod_cast k2
      have w : (0:ℝ) < q * 1000000000000000000000000 := by positivity
      have a1 := mul_le_mul_of_nonneg_right h0.1 w.le
      have a2 := mul_le_mul_of_nonneg_right h0.2 w.le
      simp only [List.getElem_cons_zero, prodT]
      generalize (gr T e.1 e.2 : ℝ) = g at *
      have e1 : (x 0 - g / 10 ^ 24) * (q * 1000000000000000000000000) = x 0 * (q * 1000000000000000000000000) - g * q := by ring
      have e2 : (p : ℝ) / q * (q * 1000000000000000000000000) = p * 1000000000000000000000000 := by field_simp
      rw [abs_le]
      constructor
      · refine le_of_mul_le_mul_right ?_ w
        rw [neg_mul, e1, e2]; linarith
      · refine le_of_mul_le_mul_right ?_ w
        rw [e1, e2]; linarith

/-- **the neighbourhood of the best configuration** -/
theorem shut_unique {X : Fin n → V} {T : List (List Int)} {del : ℝ} (g : SUniqueL h c X (both h Eh) M (prodT T) del) {p q : ℕ} (q0 : 0 < q) (hdel : del = (p : ℝ) / q) {B : List Iv}
    (ok : uniOk T p q Eh B = true) (ok' : uniOk T p q (Eh.map fun e => (tau h e.1, tau h e.2)) B = true) : Shut h c Q M G Eh B fun Z => CongruentL Z X := fun Z a _ o _ x => by
  refine g Z a ⟨fun e he => ?_, o⟩
  rw [hdel]
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := uniOk_sound q0 ok x i hi
    rwa [xs_get h Z hi] at this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := uniOk_sound q0 ok' x i hi
    rw [xs_get h Z (by simpa using hi)] at this
    simpa [ip_tau] using this

/-! ## the angle sums on a box -/

theorem mapOk_spec {G : Geo} {ch : List (ℕ × ℕ × List ℕ)} {E : List (ℕ × ℕ)} {half : List T3} (ok : mapOk n G ch E half = true) :
    G.n = n ∧ half.length = G.T.length ∧ (∀ T ∈ mkT half G.T, trOk n (fun e => E.getD e (0, 0)) T = true) ∧ (∀ e ∈ E, e.1 < n + n ∧ e.2 < n + n ∧ e.1 ≠ e.2) ∧ (ch.map fun c => c.1).Perm (List.range (n + n)) ∧
      (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : T3)).Perm ((half ++ half.map (mateT (LocK.mate n))).flatMap rot3) := by
  simp only [mapOk, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := ok
  exact ⟨Nat.eq_of_beq_eq_true a, Nat.eq_of_beq_eq_true b, c, fun x hx => ⟨(d x hx).1.1, (d x hx).1.2, fun q => by have := (d x hx).2; rw [q] at this; simp at this⟩, permN_sound e, permT_sound f⟩

theorem lift_mate (h : N = n + n) (Z : Fin n → V) {i : ℕ} (hi : i < n + n) : ex (lift h Z) (LocK.mate n i) = -ex (lift h Z) i := by
  have hj : LocK.mate n i < N := by rw [LocK.mate_eq]; split_ifs <;> omega
  have e : (⟨LocK.mate n i, hj⟩ : Fin N) = tau h ⟨i, by omega⟩ := Fin.ext (by rw [tau_val]; exact LocK.mate_eq n i)
  have a := ex_val (lift h Z) ⟨LocK.mate n i, hj⟩
  have b := ex_val (lift h Z) ⟨i, by omega⟩
  simp only at a b
  rw [a, b, e, (lift_anti h Z).neg]

/-- **the angle sums** hold for all lines in a box with `fourOk` -/
theorem sys_box {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M) {st : List Iv}
    (len : st.length = G.E) (four : fourOk G st = true) {Z : Fin n → V} (sp : OnSphere Z) (o : Ori M (lift h Z)) (b : InB st (xs h Eh Z)) : SysG G (xs h Eh Z) := by
  obtain ⟨en, el, tr, _, all, chains⟩ := mapOk_spec map
  set W := ex (lift h Z) with hW
  have nW : ∀ i, ‖W i‖ = 1 := ex_unit (lift_sphere h sp)
  have neg : ∀ i < n + n, W (LocK.mate n i) = -W i := fun i hi => lift_mate h Z hi
  have mt : (mkT (Mh.map t3) G.T).map Trl.t = Mh.map t3 := mkT_t el
  obtain ⟨s, hs, os⟩ := o
  have ori : ∀ T ∈ mkT (Mh.map t3) G.T, 0 < s * det3 (W T.t.1) (W T.t.2.1) (W T.t.2.2) := fun T hT => by
    have : T.t ∈ Mh.map t3 := by rw [← mt]; exact List.mem_map.mpr ⟨T, hT, rfl⟩
    obtain ⟨f, hf, e⟩ := List.mem_map.mp this
    rw [← e]
    simp only [t3, hW, ex_val]
    exact os f (sb f hf)
  have geo' := geo
  simp only [geoOk, Bool.and_eq_true, List.all_eq_true, nd_iff, Nat.blt_eq] at geo'
  have idx : ∀ t ∈ G.T, t.x < st.length ∧ t.y < st.length ∧ t.z < st.length := fun t ht => by
    obtain ⟨_, _, _, a, b, c⟩ := geo'.1 t ht
    rw [len]; exact ⟨a, b, c⟩
  -- the determinants
  have det : ∀ t ∈ G.T, 0 < D (xs h Eh Z t.x) (xs h Eh Z t.y) (xs h Eh Z t.z) := fun t ht => by
    have : t ∈ (mkT (Mh.map t3) G.T).map fun T => (⟨T.f.a, T.f.b, T.f.c, T.f.e1, T.f.e2, T.f.e3, t.f, t.g, t.h⟩ : Tr) := by
      rw [mkT_map (fun a b c x y z => (⟨a, b, c, x, y, z, t.f, t.g, t.h⟩ : Tr)) el]
      exact List.mem_map.mpr ⟨t, ht, rfl⟩
    obtain ⟨T, hT, e⟩ := List.mem_map.mp this
    have ok := tr T hT
    simp only [trOk, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨l1, l2⟩, l3⟩, _⟩, _⟩, _⟩, e1⟩, e2⟩, e3⟩ := ok
    have x1 : xs h Eh Z t.x = Tammes.Loc.K.ip W T.t.2.1 T.t.2.2 := by rw [← e]; exact same_ip neg e1 l2 l3
    have x2 : xs h Eh Z t.y = Tammes.Loc.K.ip W T.t.2.2 T.t.1 := by rw [← e]; exact same_ip neg e2 l3 l1
    have x3 : xs h Eh Z t.z = Tammes.Loc.K.ip W T.t.1 T.t.2.1 := by rw [← e]; exact same_ip neg e3 l1 l2
    have q := det3_sq (W T.t.1) (W T.t.2.1) (W T.t.2.2)
    have p := ori T hT
    have p0 : det3 (W T.t.1) (W T.t.2.1) (W T.t.2.2) ≠ 0 := fun z => by rw [z, mul_zero] at p; exact lt_irrefl _ p
    have p1 := pow_pos (abs_pos.mpr p0) 2
    rw [sq_abs, q] at p1
    simp only [real_inner_self_eq_norm_sq, nW] at p1
    rw [x1, x2, x3]
    unfold D Tammes.Loc.K.ip
    rw [real_inner_comm (W T.t.2.2) (W T.t.1)] at p1
    linarith
  -- the sums around the vertices
  have small : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => ag W (c.1, p)).sum < 4 * π := fun c hc => by
    have cl : c.1 < n + n := List.mem_range.mp (all.subset (List.mem_map.mpr ⟨c, hc, rfl⟩))
    have n0 : 0 < n := by omega
    refine (vertex_le tr (by rw [mt]; exact chains) neg hc cl).trans_lt ?_
    refine lt_of_eq_of_lt (congrArg List.sum (mkT_map (fun a b d x y z => gT (if a = c.1 % n then 1 else 0) (if b = c.1 % n then 1 else 0) (if d = c.1 % n then 1 else 0) (xs h Eh Z x) (xs h Eh Z y) (xs h Eh Z z)) el)) ?_
    exact four_sum four b idx det (by rw [en]; exact Nat.mod_lt _ n0)
  have sys := sys_of tr all (by rw [mt]; exact chains) nW neg ⟨s, hs, ori⟩ small
  intro w
  have := (congrArg List.sum (mkT_map (fun a b d x y z => gT (w a) (w b) (w d) (xs h Eh Z x) (xs h Eh Z y) (xs h Eh Z z)) el)).symm.trans (sys w)
  rw [en]; exact this

/-- **`Shut` on a box with `fourOk`**: the angle sums need not be assumed -/
theorem Shut.use {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} {st : List Iv} (s : Shut h c Q M G Eh st C) (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M)
    (len : Nat.beq st.length G.E = true) (four : fourOk G st = true) {Z : Fin n → V} (hZ : SepL c Z) (o : Ori M (lift h Z)) (q : Q Z) (b : InB st (xs h Eh Z)) : C Z :=
  s Z hZ q o (sys_box map geo sb (Nat.eq_of_beq_eq_true len) four hZ.1 o b) b

theorem rootOk_sound {q a d : ℕ} (q0 : 0 < q) (d0 : 0 < d) : ∀ {b : List (ℤ × Option ℕ)} {st : List Iv}, rootOk q a d b st = true → b.length = st.length ∧ ∀ {x : ℕ → ℝ},
    (∀ i (hi : i < b.length), x i ≤ (a : ℝ) / d ∧ -((b[i].1 : ℝ) / q) ≤ x i ∧ (b[i].2.isSome = true → x i ≤ ((b[i].2.getD 0 : ℕ) : ℝ) / q)) → InB st x
  | [], [], _ => ⟨rfl, fun _ i hi => by simp at hi⟩
  | [], _ :: _, k => by simp [rootOk] at k
  | _ :: _, [], k => by simp [rootOk] at k
  | r :: b, e :: st, k => by
    simp only [rootOk, Bool.and_eq_true] at k
    obtain ⟨⟨k1, k2⟩, k3⟩ := k
    obtain ⟨len, ih⟩ := rootOk_sound q0 d0 k3
    refine ⟨by simp [len], fun {x} hx i hi => ?_⟩
    have q0' : (0:ℝ) < q := by exact_mod_cast q0
    have d0' : (0:ℝ) < d := by exact_mod_cast d0
    cases i with
    | succ i =>
      have := ih (x := fun i => x (i + 1)) (fun i hi => by have := hx (i + 1) (by simpa using hi); simpa only [List.getElem_cons_succ] using this) i (by simpa using hi)
      simpa using this
    | zero =>
      obtain ⟨hc, hl, hu⟩ := hx 0 (by simp)
      obtain ⟨r1, r2⟩ := r
      simp only [List.getElem_cons_zero] at hl hu
      simp only [List.getD_cons_zero]
      have co : Nat.ble (Nat.mul 1073741824 a) (Nat.mul e.hi d) = true → x 0 * 1073741824 ≤ e.hi := fun k => by
        simp only [Nat.ble_eq, Nat.mul_eq] at k
        have k' : (1073741824 : ℝ) * a ≤ e.hi * d := by exact_mod_cast k
        rw [le_div_iff₀ d0'] at hc
        exact le_of_mul_le_mul_right (by nlinarith) d0'
      constructor
      · cases r1 with
        | ofNat m =>
          have k1' : m + e.lo = 0 := Nat.eq_of_beq_eq_true k1
          have m0 : m = 0 := by omega
          have e0 : e.lo = 0 := by omega
          subst m0
          rw [e0]
          simp at hl
          push_cast; linarith
        | negSucc m =>
          simp only [Nat.ble_eq, Nat.mul_eq, Nat.add_eq] at k1
          have k1' : (e.lo : ℝ) * q ≤ 1073741824 * (m + 1) := by exact_mod_cast k1
          rw [Int.cast_negSucc, neg_div, neg_neg, div_le_iff₀ q0'] at hl
          push_cast at hl
          exact le_of_mul_le_mul_right (by nlinarith) q0'
      · cases r2 with
        | none => exact co k2
        | some m =>
          simp only [Bool.or_eq_true] at k2
          rcases k2 with k2 | k2
          · simp only [Nat.ble_eq, Nat.mul_eq] at k2
            have k2' : (1073741824 : ℝ) * m ≤ e.hi * q := by exact_mod_cast k2
            have := hu rfl
            simp only [Option.getD_some] at this
            rw [le_div_iff₀ q0'] at this
            exact le_of_mul_le_mul_right (by nlinarith) q0'
          · exact co k2

/-- the lines of a region lie in the box of `rootOk` -/
theorem box_of_reg {ch : List (ℕ × ℕ × List ℕ)} {half : List T3} (map : mapOk n G ch (lb Eh) half = true) (c1 : -1 ≤ c) {a d : ℕ} (d0 : 0 < d) (cu : c ≤ (a : ℝ) / d) {q : ℕ} (q0 : 0 < q)
    {b : List (ℤ × Option ℕ)} {st : List Iv} (root : rootOk q a d b st = true) (len : st.length = Eh.length) {Z : Fin n → V} (hZ : SepL c Z)
    (near : NearR (mkReg (both h Eh) b) q M (prodI fun _ _ => 0) (lift h Z)) : InB st (xs h Eh Z) := by
  obtain ⟨l, k⟩ := rootOk_sound q0 d0 root
  obtain ⟨_, _, _, lab, _⟩ := mapOk_spec map
  refine k fun i hi => ?_
  have i1 : i < Eh.length := by omega
  have ne : Eh[i].1 ≠ Eh[i].2 := fun e => by
    refine (lab ((Eh[i].1 : ℕ), (Eh[i].2 : ℕ)) (List.mem_map.mpr ⟨Eh[i], List.getElem_mem i1, rfl⟩)).2.2 ?_
    simp only [e]
  have z : ((⟨Eh[i].1, Eh[i].2, b[i].1, b[i].2.isSome, b[i].2.getD 0⟩ : Rg N)) ∈ mkReg (both h Eh) b := by
    unfold mkReg
    refine List.mem_map.mpr ⟨(Eh[i], b[i]), ?_, rfl⟩
    have e : (both h Eh).zip (b ++ b) = Eh.zip b ++ (Eh.map fun e => (tau h e.1, tau h e.2)).zip b := List.zip_append (by omega)
    rw [e]
    refine List.mem_append_left _ ?_
    have : (Eh.zip b)[i]'(by simp; omega) = (Eh[i], b[i]) := List.getElem_zip
    rw [← this]; exact List.getElem_mem _
  have w := near.1 _ z
  simp only [prodI, Int.cast_zero, zero_div, sub_zero] at w
  rw [xs_get h Z i1]
  exact ⟨((hZ.lift h c1).2 _ _ ne).trans cu, w⟩

/-- **A region without configurations or with one**: the form that the certificates use. `ch`, `Mh`, `geoOk`, `mapOk`: the map; `st`: the box of the region -/
theorem goes_of_shut {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} {st : List Iv} {X : Fin n → V} (s : Shut h c (fun _ => True) M G Eh st fun Z => CongruentL Z X)
    (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M) (len : Nat.beq st.length G.E = true) (el : Nat.beq Eh.length G.E = true) (four : fourOk G st = true)
    (c1 : -1 ≤ c) {a d : ℕ} (d0 : 0 < d) (cu : c ≤ (a : ℝ) / d) {q : ℕ} (q0 : 0 < q) {b : List (ℤ × Option ℕ)} (root : rootOk q a d b st = true) : Goes h c X q M (mkReg (both h Eh) b) := fun Z hZ near =>
  s.use map geo sb len four hZ near.2 trivial (box_of_reg map c1 d0 cu q0 root ((Nat.eq_of_beq_eq_true len).trans (Nat.eq_of_beq_eq_true el).symm) hZ near)

/-- the same with a property `Q` of the lines (the convexity cuts) and any conclusion; with `C = fun _ => False` the region is empty -/
theorem none_of_shut {ch : List (ℕ × ℕ × List ℕ)} {Mh : List (Triple N)} {st : List Iv} (s : Shut h c Q M G Eh st C)
    (map : mapOk n G ch (lb Eh) (Mh.map t3) = true) (geo : geoOk G = true) (sb : ∀ f ∈ Mh, f ∈ M) (len : Nat.beq st.length G.E = true) (el : Nat.beq Eh.length G.E = true) (four : fourOk G st = true)
    (c1 : -1 ≤ c) {a d : ℕ} (d0 : 0 < d) (cu : c ≤ (a : ℝ) / d) {q : ℕ} (q0 : 0 < q) {b : List (ℤ × Option ℕ)} (root : rootOk q a d b st = true) (Z : Fin n → V) (hZ : SepL c Z)
    (near : NearR (mkReg (both h Eh) b) q M (prodI fun _ _ => 0) (lift h Z)) (hQ : Q Z) : C Z :=
  s.use map geo sb len four hZ near.2 hQ (box_of_reg map c1 d0 cu q0 root ((Nat.eq_of_beq_eq_true len).trans (Nat.eq_of_beq_eq_true el).symm) hZ near)
end

end Lines.TriS
#print axioms Lines.TriS.shut_walk
#print axioms Lines.TriS.shut_goes
#print axioms Lines.TriS.shut_unique
#print axioms Lines.TriS.goes_of_shut
#print axioms Lines.TriS.none_of_shut

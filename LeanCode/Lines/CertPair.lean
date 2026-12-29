import Lines.CertPairT
import Lines.CertModel

/-! # Paired certificates: soundness

`one_sound`: an accepted certificate (`Lines/CertPairK.lean`) excludes its box for the lines whose triangulation is `full h (triQ N n F)`. `BoxQ`: the coordinates of the edges of the quotient are in
the intervals of the box. -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)

/-! ### Labels of the edges -/
/-- `0` if both labels are below `n` or both are not, otherwise `n` -/
def kz (n x u : ℕ) : ℕ := if x < n then (if u < n then 0 else n) else (if u < n then n else 0)
theorem kz_comm (n x u : ℕ) : kz n u x = kz n x u := by unfold kz; split_ifs <;> rfl
theorem kz_mod (n x u y : ℕ) : (y % n + kz n x u) % n = y % n := by unfold kz; split_ifs <;> simp
theorem canQ_eq (n x u : ℕ) : canQ n x u = if x % n < u % n then (x % n, u % n + kz n x u) else (u % n, x % n + kz n x u) := by
  have k : (Bool.rec (Bool.rec 0 n (Nat.blt u n)) (Bool.rec n 0 (Nat.blt u n)) (Nat.blt x n) : ℕ) = kz n x u := by
    unfold kz
    cases b : Nat.blt x n <;> cases c : Nat.blt u n
    · rw [if_neg (blt_no b), if_neg (blt_no c)]
    · rw [if_neg (blt_no b), if_pos (by simpa using c)]
    · rw [if_pos (by simpa using b), if_neg (blt_no c)]
    · rw [if_pos (by simpa using b), if_pos (by simpa using c)]
  rw [← k]
  show (Bool.rec (u % n, x % n + _) (x % n, u % n + _) (Nat.blt (x % n) (u % n)) : ℕ × ℕ) = _
  cases a : Nat.blt (x % n) (u % n)
  · rw [if_neg (blt_no a)]
  · rw [if_pos (by simpa using a)]
theorem sidQ_eq (n x u : ℕ) : sidQ n x u = if x % n < u % n then (if x < n then 0 else 1) else (if u < n then 1 else 0) := by
  unfold sidQ
  show (Bool.rec _ _ (Nat.blt (x % n) (u % n)) : ℕ) = _
  cases a : Nat.blt (x % n) (u % n) <;> cases b : Nat.blt x n <;> cases c : Nat.blt u n
  all_goals first
    | have a' := blt_no a
    | have a' : x % n < u % n := by simpa using a
  all_goals first
    | have b' := blt_no b
    | have b' : x < n := by simpa using b
  all_goals first
    | have c' := blt_no c
    | have c' : u < n := by simpa using c
  all_goals simp [a', b', c']
theorem canQ_comm (n x u : ℕ) : canQ n u x = canQ n x u := by
  rw [canQ_eq, canQ_eq, kz_comm]
  rcases lt_trichotomy (x % n) (u % n) with c | c | c
  · rw [if_neg (by omega), if_pos c]
  · rw [if_neg (by omega), if_neg (by omega), c]
  · rw [if_pos c, if_neg (by omega)]

variable {n N : ℕ} (h : N = n + n)
theorem tau_mod (x : Fin N) : (tau h x).1 % n = x.1 % n := by
  rw [tau_val]; split_ifs with c
  · exact Nat.add_mod_right _ _
  · conv_rhs => rw [show x.1 = x.1 - n + n by omega, Nat.add_mod_right]
theorem tau_side (x : Fin N) : (tau h x).1 < n ↔ ¬ x.1 < n := by
  have := x.2; rw [tau_val]; split_ifs with c <;> simp only [c, not_true, not_false_iff, iff_true, iff_false] <;> omega
theorem kz_tau (x u : Fin N) : kz n (tau h x).1 (tau h u).1 = kz n x.1 u.1 := by
  unfold kz; simp only [tau_side]; by_cases a : x.1 < n <;> by_cases b : u.1 < n <;> simp [a, b]
theorem canQ_tau (x u : Fin N) : canQ n (tau h x).1 (tau h u).1 = canQ n x.1 u.1 := by rw [canQ_eq, canQ_eq, tau_mod, tau_mod, kz_tau]
theorem sidQ_tau (x u : Fin N) (ne : x.1 % n ≠ u.1 % n) : sidQ n (tau h u).1 (tau h x).1 = sidQ n x.1 u.1 := by
  rw [sidQ_eq, sidQ_eq, tau_mod, tau_mod]
  simp only [tau_side]
  rcases lt_or_gt_of_ne ne with c | c
  · rw [if_neg (Nat.lt_asymm c), if_pos c]; by_cases a : x.1 < n <;> simp [a]
  · rw [if_pos c, if_neg (Nat.lt_asymm c)]; by_cases a : u.1 < n <;> simp [a]
theorem eidQ_comm (EL : List (ℕ × ℕ)) (x u : ℕ) : eidQ n EL u x = eidQ n EL x u := by unfold eidQ; rw [canQ_comm]
theorem eidQ_tau (EL : List (ℕ × ℕ)) (x u : Fin N) : eidQ n EL (tau h x).1 (tau h u).1 = eidQ n EL x.1 u.1 := by unfold eidQ; rw [canQ_tau]

variable [NeZero N]
theorem fin_of {x : ℕ} (hx : x < N) : fin N x = ⟨x, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
/-- the inner product of an edge is the one of its canonical form -/
theorem ip_can {X : Fin n → V} {s : Equiv.Perm (Fin N)} (c : Comm h s) (x u : Fin N) : ip h X s (fin N (canQ n x.1 u.1).1) (fin N (canQ n x.1 u.1).2) = ip h X s x u := by
  have hx := x.2
  have hu := u.2
  have low : ∀ k : ℕ, k < N → ¬ k < n → k % n = k - n := fun k hk hn => by
    rw [show k = k - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
  have fx : ∀ (y : Fin N) (z : ℕ), y.1 = z → fin N z = y := fun y z e => by rw [← e]; exact Fin.ext (Nat.mod_eq_of_lt y.2)
  have ft : ∀ (y : Fin N) (z : ℕ), (tau h y).1 = z → fin N z = tau h y := fun y z e => fx _ _ e
  have sw : ip h X s u x = ip h X s x u := ip_comm _ _
  have st : ip h X s (tau h x) (tau h u) = ip h X s x u := ip_tau c _ _
  have stw : ip h X s (tau h u) (tau h x) = ip h X s x u := (ip_tau c _ _).trans sw
  have tx := tau_val h x
  have tu := tau_val h u
  rw [canQ_eq]
  unfold kz
  by_cases a : x.1 < n <;> by_cases b : u.1 < n <;> simp only [a, b, if_true, if_false] at tx tu ⊢
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b]
    split_ifs
    · exact congrArg₂ (ip h X s) (fx x _ rfl) (fx u _ rfl)
    · exact (congrArg₂ (ip h X s) (fx u _ rfl) (fx x _ rfl)).trans sw
  · rw [Nat.mod_eq_of_lt a, low _ hu b]
    split_ifs
    · exact congrArg₂ (ip h X s) (fx x _ rfl) (fx u _ (by dsimp only; omega))
    · exact (congrArg₂ (ip h X s) (ft u _ tu) (ft x _ tx)).trans stw
  · rw [Nat.mod_eq_of_lt b, low _ hx a]
    split_ifs
    · exact (congrArg₂ (ip h X s) (ft x _ tx) (ft u _ tu)).trans st
    · exact (congrArg₂ (ip h X s) (fx u _ rfl) (fx x _ (by dsimp only; omega))).trans sw
  · rw [low _ hx a, low _ hu b]
    split_ifs
    · exact (congrArg₂ (ip h X s) (ft x _ tx) (ft u _ tu)).trans st
    · exact (congrArg₂ (ip h X s) (ft u _ tu) (ft x _ tx)).trans stw

/-! ### The data of a map -/
omit [NeZero N] h in
theorem bits_spec : ∀ (l : List ℕ) (m : ℕ) (b : Bool), (bits l m b).2 = true → b = true ∧ l.Nodup ∧ ∀ i ∈ l, m.testBit i = false
  | [], m, b, e => ⟨e, List.nodup_nil, fun i hi => absurd hi (by simp)⟩
  | i :: l, m, b, e => by
    have e : (force (m ||| 2 ^ i) fun m' => bits l m' (and2 b (Nat.beq (m &&& 2 ^ i) 0))).2 = true := e
    rw [fast_force] at e
    obtain ⟨a, c, d⟩ := bits_spec l _ _ e
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    have hi : m.testBit i = false := by
      have a2 : m &&& 2 ^ i = 0 := Nat.eq_of_beq_eq_true a2
      rw [Nat.and_two_pow] at a2
      cases k : m.testBit i with
      | false => rfl
      | true => rw [k] at a2; have := Nat.two_pow_pos i; simp at a2
    have ne : ∀ j ∈ l, j ≠ i ∧ m.testBit j = false := fun j hj => by
      have := d j hj
      rw [Nat.testBit_or, Bool.or_eq_false_iff, Nat.testBit_two_pow] at this
      exact ⟨fun k => by simp [k] at this, this.1⟩
    exact ⟨a1, List.nodup_cons.mpr ⟨fun k => (ne i k).1 rfl, c⟩, fun j hj => (List.mem_cons.mp hj).elim (fun k => k ▸ hi) fun k => (ne j k).2⟩

/-- the dart `x u` belongs to an edge of the list -/
structure DartQ (n : ℕ) (EL : List (ℕ × ℕ)) (x u : ℕ) : Prop where
  lx : x < 2 * n
  lu : u < 2 * n
  ne : x % n ≠ u % n
  lt : eidQ n EL x u < EL.length
  can : nth (0, 0) EL (eidQ n EL x u) = canQ n x u
structure MapQ (n F : ℕ) (EL : List (ℕ × ℕ)) : Prop where
  n32 : n ≤ 32
  n1 : 1 < n
  len : EL.length = 3 * n - 3
  lab : ∀ i < EL.length, (nth (0, 0) EL i).1 < n ∧ (nth (0, 0) EL i).2 < 2 * n ∧ (nth (0, 0) EL i).1 < (nth (0, 0) EL i).2 % n
  dart : ∀ t ∈ decQ (2 * n - 2) F, DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1
  nodup : (sidesQ n EL.length EL (decQ (2 * n - 2) F)).Nodup
omit h [NeZero N] in
theorem dartQ_sound {EL : List (ℕ × ℕ)} {x u : ℕ} (e : dartQ n EL x u = true) : DartQ n EL x u := by
  unfold dartQ at e
  simp only [and2_iff] at e
  obtain ⟨a, b, c, d, e, f⟩ := e
  refine ⟨by simpa using a, by simpa using b, fun k => ?_, by simpa using d, Prod.ext (Nat.eq_of_beq_eq_true e) (Nat.eq_of_beq_eq_true f)⟩
  have : Nat.beq (x % n) (u % n) = true := by rw [k]; exact Nat.beq_refl _
  have c : (!Nat.beq (x % n) (u % n)) = true := c
  rw [this] at c; exact absurd c (by decide)
theorem decQ_len : ∀ k F : ℕ, (decQ k F).length = k
  | 0, _ => rfl
  | k + 1, F => congrArg Nat.succ (decQ_len k (F >>> 18))
theorem sidesQ_len (n E : ℕ) (EL : List (ℕ × ℕ)) : ∀ l : List (ℕ × ℕ × ℕ), (sidesQ n E EL l).length = 3 * l.length
  | [] => rfl
  | t :: l => by show (sidesQ n E EL l).length + 1 + 1 + 1 = 3 * (l.length + 1); rw [sidesQ_len n E EL l]; ring
/-- the triples of the map -/
def triQ (N n F : ℕ) [NeZero N] : List (Triple N) := (decQ (2 * n - 2) F).map fun t => (fin N t.1, fin N t.2.1, fin N t.2.2)

/-- the coordinate of the edge `i` of the list -/
def xe (h : N = n + n) (c0 : ℝ) (X : Fin n → V) (s : Equiv.Perm (Fin N)) (EL : List (ℕ × ℕ)) (i : ℕ) : ℝ := xc c0 (ip h X s (fin N (nth (0, 0) EL i).1) (fin N (nth (0, 0) EL i).2))
/-- the coordinates of all edges are in the intervals of the box `Z` -/
def BoxQ (h : N = n + n) (c0 : ℝ) (EL : List (ℕ × ℕ)) (Z : ℕ) (X : Fin n → V) (s : Equiv.Perm (Fin N)) : Prop := ∀ i < EL.length, InF (fld Z i) (xe h c0 X s EL i)
/-- the path rows hold for all lines with the triangulation -/
def PathsOK (h : N = n + n) (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) (PT : List (ℕ × ℕ × ℕ)) : Prop := ∀ (X : Fin n → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ) (s : Equiv.Perm (Fin N)),
  SepL c0 X → Seen h c0 X T R g s → Shows T s (full h (triQ N n F)) → ∀ k ∈ PT, PathOK EL.length (xe h c0 X s EL) k
theorem PathsOK.nil (h : N = n + n) (c0 : ℝ) (F : ℕ) (EL : List (ℕ × ℕ)) : PathsOK h c0 F EL [] := fun _ _ _ _ _ _ _ _ _ hk => absurd hk (by simp)

variable {F : ℕ} {EL : List (ℕ × ℕ)}
include h in
theorem DartQ.fv {x u : ℕ} (d : DartQ n EL x u) : ((fin N x : Fin N) : ℕ) = x ∧ ((fin N u : Fin N) : ℕ) = u :=
  ⟨Nat.mod_eq_of_lt (by have := d.lx; omega), Nat.mod_eq_of_lt (by have := d.lu; omega)⟩
theorem DartQ.xe_eq {c0 : ℝ} {X : Fin n → V} {s : Equiv.Perm (Fin N)} (c : Comm h s) {x u : ℕ} (d : DartQ n EL x u) :
    xe h c0 X s EL (eidQ n EL x u) = xc c0 (ip h X s (fin N x) (fin N u)) := by
  unfold Pair.xe
  rw [d.can, ← ip_can h c (fin N x) (fin N u), (d.fv h).1, (d.fv h).2]

/-- every edge is a side of a triple of the list -/
theorem MapQ.side (m : MapQ n F EL) {j : ℕ} (hj : j < 2 * EL.length) : j ∈ sidesQ n EL.length EL (decQ (2 * n - 2) F) := by
  classical
  have sub : (sidesQ n EL.length EL (decQ (2 * n - 2) F)).toFinset ⊆ Finset.range (2 * EL.length) := by
    have : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1) → ∀ i ∈ sidesQ n EL.length EL l, i < 2 * EL.length := by
      intro l
      induction l with
      | nil => intro _ i hi; exact absurd hi (by simp [sidesQ])
      | cons t l ih =>
        intro ht i hi
        obtain ⟨a, b, c⟩ := ht t (List.mem_cons_self ..)
        have bd : ∀ x u, DartQ n EL x u → eidQ n EL x u + EL.length * sidQ n x u < 2 * EL.length := fun x u d => by
          have := d.lt; have := Nat.mul_le_mul_left EL.length (sidQ_le n x u); omega
        have hi : i ∈ (_ :: _ :: _ :: sidesQ n EL.length EL l) := hi
        simp only [List.mem_cons] at hi
        rcases hi with rfl | rfl | rfl | hi
        · exact bd _ _ a
        · exact bd _ _ b
        · exact bd _ _ c
        · exact ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) i hi
    intro i hi
    exact Finset.mem_range.mpr (this _ m.dart i (List.mem_toFinset.mp hi))
  have := Finset.eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup m.nodup, sidesQ_len, decQ_len, Finset.card_range, m.len]; have := m.n1; omega)
  rw [← List.mem_toFinset, this]; exact Finset.mem_range.mpr hj
theorem MapQ.sum (m : MapQ n F EL) (f : ℕ → ℝ) : ((sidesQ n EL.length EL (decQ (2 * n - 2) F)).map f).sum = ∑ e ∈ Finset.range EL.length, (f e + f (EL.length + e)) := by
  classical
  rw [← List.sum_toFinset f m.nodup, Finset.sum_add_distrib, ← Finset.sum_range_add, show EL.length + EL.length = 2 * EL.length by ring]
  refine Finset.sum_congr (Finset.ext fun j => ⟨fun hj => ?_, fun hj => List.mem_toFinset.mpr (m.side (Finset.mem_range.mp hj))⟩) fun _ _ => rfl
  have sub : Finset.range (2 * EL.length) ⊆ (sidesQ n EL.length EL (decQ (2 * n - 2) F)).toFinset := fun j hj => List.mem_toFinset.mpr (m.side (Finset.mem_range.mp hj))
  have := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup m.nodup, sidesQ_len, decQ_len, Finset.card_range, m.len]; have := m.n1; omega)
  rw [this]; exact hj
/-- every edge has a dart in the list -/
theorem MapQ.edge (m : MapQ n F EL) {e : ℕ} (he : e < EL.length) : ∃ t ∈ decQ (2 * n - 2) F, e = eidQ n EL t.1 t.2.1 ∨ e = eidQ n EL t.2.1 t.2.2 ∨ e = eidQ n EL t.2.2 t.1 := by
  have key : ∀ l : List (ℕ × ℕ × ℕ), (∀ t ∈ l, DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1) → e ∈ sidesQ n EL.length EL l →
      ∃ t ∈ l, e = eidQ n EL t.1 t.2.1 ∨ e = eidQ n EL t.2.1 t.2.2 ∨ e = eidQ n EL t.2.2 t.1 := by
    intro l
    induction l with
    | nil => intro _ hi; exact absurd hi (by simp [sidesQ])
    | cons t l ih =>
      intro ht hi
      have z : ∀ x u, e = eidQ n EL x u + EL.length * sidQ n x u → e = eidQ n EL x u := fun x u k => by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (sidQ_le n x u) with q | q <;> rw [q] at k <;> omega
      have hi : e ∈ (_ :: _ :: _ :: sidesQ n EL.length EL l) := hi
      simp only [List.mem_cons] at hi
      rcases hi with k | k | k | k
      · exact ⟨t, List.mem_cons_self .., .inl (z _ _ k)⟩
      · exact ⟨t, List.mem_cons_self .., .inr (.inl (z _ _ k))⟩
      · exact ⟨t, List.mem_cons_self .., .inr (.inr (z _ _ k))⟩
      · obtain ⟨t', a, b⟩ := ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht')) k
        exact ⟨t', List.mem_cons_of_mem _ a, b⟩
  exact key _ m.dart (m.side (by omega))

/-! ### One certificate -/
/-- **A paired certificate excludes a box.** -/
theorem one_sound {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) {T : T8} (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) (m : MapQ n F EL) {PT : List (ℕ × ℕ × ℕ)} (hP : PathsOK h c0 F EL PT)
    {P : Mq} (eP : P = mkMq n F EL) {C : Rq} {Z s0 : ℕ} (ok : one T PT P C (salt Z s0) = true) {X : Fin n → V} {A : Atlas N} {R g : Fin N → Fin N → ℝ} {s : Equiv.Perm (Fin N)}
    (sep : SepL c0 X) (S : Seen h c0 X A R g s) (Sh : Shows A s (full h (triQ N n F))) : ¬ BoxQ h c0 EL Z X s := by
  classical
  subst eP
  intro box
  obtain ⟨hS, ok⟩ := and2_iff.mp ok
  obtain ⟨hE, hF⟩ := and2_iff.mp ok
  rw [fast_force] at hF
  have n1 := m.n1
  have lab : ∀ i < EL.length, (nth (0, 0) EL i).1 < n ∧ (nth (0, 0) EL i).2 % n < n := fun i hi => ⟨(m.lab i hi).1, Nat.mod_lt _ (by omega)⟩
  have hE := edges_spec lab (by rw [m.len]; have := m.n32; omega) hE
  set l := decQ (2 * n - 2) F with hl
  have hF : ∀ p ∈ l.zip (Ml C.R 0 l), Bd n EL C.R c0 Z p.1 p.2 := faces_spec HT _ 0 (fun t ht => ⟨(m.dart t ht).1.lt, (m.dart t ht).2.1.lt, (m.dart t ht).2.2.lt⟩) hF
  -- the numbers of the darts
  let w : Fin N → ℤ := fun x => wv C.R (x.1 % n)
  let e : Fin N → Fin N → ℕ := fun x u => eidQ n EL x.1 u.1
  let n0 : Fin N → Fin N → ℤ := fun x u => zW C.R.W (20 * e x u) - w x - w u
  let k : Fin N → Fin N → ℤ := fun x u => vb C.R.n (20 * e x u)
  let q : Fin N → Fin N → ℤ := fun x u => zb C.R.q (20 * e x u)
  let b : Fin N → Fin N → ℤ := fun x u => if x.1 % n = u.1 % n then 0 else zb C.R.b (20 * (e x u + EL.length * sidQ n x.1 u.1))
  let B : Fin N → Fin N → ℕ := fun x u => fld Z (e x u)
  have ec : ∀ x u, e u x = e x u := fun x u => eidQ_comm EL _ _
  have et : ∀ x u, e (tau h x) (tau h u) = e x u := fun x u => eidQ_tau h EL _ _
  have wt : ∀ x, w (tau h x) = w x := fun x => by simp only [w]; rw [tau_mod]
  have sy : SymW h w n0 k q b B := by
    refine ⟨wt, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_, fun x u => ?_⟩
    · simp only [n0]; rw [ec]; ring
    · simp only [k]; rw [ec]
    · simp only [q]; rw [ec]
    · simp only [B]; rw [ec]
    · simp only [n0]; rw [et, wt, wt]
    · simp only [k]; rw [et]
    · simp only [q]; rw [et]
    · simp only [B]; rw [et]
    · simp only [b]
      rw [tau_mod, tau_mod, et, ec]
      by_cases c : x.1 % n = u.1 % n
      · rw [if_pos c, if_pos c.symm]
      · rw [if_neg c, if_neg fun k => c k.symm, sidQ_tau h x u c]
  -- the darts of the triples
  have dn0 : ∀ {x u : ℕ}, DartQ n EL x u → n0 (fin N x) (fin N u) = nz n EL C.R (eidQ n EL x u) := fun {x u} d => by
    simp only [n0, w, e]; unfold nz
    rw [(d.fv h).1, (d.fv h).2, d.can, canQ_eq]
    split_ifs with c
    · rw [kz_mod]
    · rw [kz_mod]; ring
  have dbox : ∀ {x u : ℕ}, DartQ n EL x u → InF (B (fin N x) (fin N u)) (xc c0 (ip h X s (fin N x) (fin N u))) := fun {x u} d => by
    have := box _ d.lt
    rw [d.xe_eq h S.comm] at this
    simp only [B, e]; rw [(d.fv h).1, (d.fv h).2]; exact this
  have dpos : ∀ {x u : ℕ}, DartQ n EL x u → polyOK (n0 (fin N x) (fin N u)) (k (fin N x) (fin N u)) (q (fin N x) (fin N u)) (B (fin N x) (fin N u)) = true := fun {x u} d => by
    rw [dn0 d]; simp only [k, q, B, e]; rw [(d.fv h).1, (d.fv h).2]; exact hE _ d.lt
  have dco : ∀ {x u : ℕ}, DartQ n EL x u → co (Ep C.R (20 * eidQ n EL x u) (20 * (eidQ n EL x u + EL.length * sidQ n x u))) 1 =
      (w (fin N x) + w (fin N u) + n0 (fin N x) (fin N u), k (fin N x) (fin N u), q (fin N x) (fin N u), b (fin N x) (fin N u)) := fun {x u} d => by
    rw [co_Ep]; simp only [n0, k, q, b, e]; rw [(d.fv h).1, (d.fv h).2, if_neg d.ne, show ∀ a b c : ℤ, a + b + (c - a - b) = c by intros; ring]
  have hB : ∀ {x u : ℕ}, DartQ n EL x u → B (fin N x) (fin N u) = fld Z (eidQ n EL x u) := fun {x u} d => by simp only [B, e]; rw [(d.fv h).1, (d.fv h).2]
  -- the bounds
  let tq : ℕ × ℕ × ℕ → Triple N := fun t => (fin N t.1, fin N t.2.1, fin N t.2.2)
  have eH : triQ N n F = l.map tq := rfl
  have ln : (Ml C.R 0 l).length = l.length := Ml_len _ _
  set L := (triQ N n F).zip (Ml C.R 0 l) with hL
  have fs : L.map Prod.fst = triQ N n F := List.map_fst_zip (by rw [ln, eH, List.length_map])
  have sn : L.map Prod.snd = Ml C.R 0 l := List.map_snd_zip (by rw [ln, eH, List.length_map])
  have nd : (L.map Prod.fst).Nodup := by rw [fs]; exact (List.nodup_append.mp Sh.nodup).1
  have a := S.pair h0 h1 sep Sh sy (fun f hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (eH ▸ hf)
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      exact ⟨dbox d1, dbox d2, dbox d3⟩) (fun f hf => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (eH ▸ hf)
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      exact ⟨dpos d1, dpos d2, dpos d3⟩) (getZ L) (fun f hf => by
      rw [← fs] at hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      rw [getZ_mem nd hp]
      rw [hL, eH, List.zip_map_left] at hp
      obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨d1, d2, d3⟩ := m.dart p.1 (List.of_mem_zip hq).1
      have := hF p hq
      unfold Bd at this
      rw [dco d1, dco d2, dco d3, ← hB d1, ← hB d2, ← hB d3] at this
      exact this)
  -- the sums
  have s1 : (∑ x : Fin N, (w x : ℝ)) = 2 * ((∑ k ∈ Finset.range n, wv C.R k : ℤ) : ℝ) := by
    have : (∑ x : Fin N, w x) = 2 * ∑ k ∈ Finset.range n, wv C.R k := by
      rw [Fin.sum_univ_eq_sum_range (fun x => wv C.R (x % n)) N, h, Finset.sum_range_add, two_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_
      · rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    rw [← Int.cast_sum, this]; push_cast; ring
  have s2 : ((triQ N n F).map fun f => (getZ L f : ℝ) / 2 ^ 16).sum = (((Ml C.R 0 l).sum : ℤ) : ℝ) / 2 ^ 16 := by
    have k1 : ∀ K : List (Triple N), (K.map fun t => (getZ L t : ℝ) / 2 ^ 16).sum = (((K.map (getZ L)).sum : ℤ) : ℝ) / 2 ^ 16 := by
      intro K; induction K with
      | nil => simp
      | cons x K ih => simp only [List.map_cons, List.sum_cons]; rw [ih, Int.cast_add]; ring
    rw [k1]; congr 2
    conv_rhs => rw [← sn]
    rw [← fs, List.map_map]
    exact congrArg _ (List.map_congr_left fun p hp => getZ_mem nd hp)
  let x' : ℕ → ℝ := xe h c0 X s EL
  have s3 : ((triQ N n F).map fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2) + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)).sum =
      ∑ e ∈ Finset.range EL.length, (az C.R EL.length e : ℝ) * x' e := by
    let f : ℕ → ℝ := fun j => (zb C.R.b (20 * j) : ℝ) * x' (j % EL.length)
    have df : ∀ {x u : ℕ}, DartQ n EL x u → (b (fin N x) (fin N u) : ℝ) * xc c0 (ip h X s (fin N x) (fin N u)) = f (eidQ n EL x u + EL.length * sidQ n x u) := fun {x u} d => by
      simp only [b, f, e, x']; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.lt, d.xe_eq h S.comm, (d.fv h).1, (d.fv h).2, if_neg d.ne]
    have := m.sum f
    have e2 : ∑ e ∈ Finset.range EL.length, (f e + f (EL.length + e)) = ∑ e ∈ Finset.range EL.length, (az C.R EL.length e : ℝ) * x' e := by
      refine Finset.sum_congr rfl fun e he => ?_
      have he := Finset.mem_range.mp he
      simp only [f]; unfold az
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt he]; push_cast; ring
    rw [← e2, ← this, eH, List.map_map]
    have key : ∀ l' : List (ℕ × ℕ × ℕ), (∀ t ∈ l', DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1) →
        (l'.map ((fun f => (b f.1 f.2.1 : ℝ) * xc c0 (ip h X s f.1 f.2.1) + b f.2.1 f.2.2 * xc c0 (ip h X s f.2.1 f.2.2) + b f.2.2 f.1 * xc c0 (ip h X s f.2.2 f.1)) ∘ tq)).sum =
          ((sidesQ n EL.length EL l').map f).sum := by
      intro l'
      induction l' with
      | nil => intro _; rfl
      | cons t l' ih =>
        intro ht
        obtain ⟨d1, d2, d3⟩ := ht t (List.mem_cons_self ..)
        rw [List.map_cons, List.sum_cons, ih fun t ht' => ht t (List.mem_cons_of_mem _ ht')]
        have : sidesQ n EL.length EL (t :: l') = (eidQ n EL t.1 t.2.1 + EL.length * sidQ n t.1 t.2.1) :: (eidQ n EL t.2.1 t.2.2 + EL.length * sidQ n t.2.1 t.2.2) ::
          (eidQ n EL t.2.2 t.1 + EL.length * sidQ n t.2.2 t.1) :: sidesQ n EL.length EL l' := rfl
        rw [this]
        simp only [List.map_cons, List.sum_cons, Function.comp_apply, tq]
        rw [df d1, df d2, df d3]; ring
    exact key l m.dart
  rw [s1, s2, s3, Ml_sum, decQ_len] at a
  -- the intervals
  have hx : ∀ e < EL.length, ((fld Z e % 4096 : ℕ) : ℝ) ≤ 1024 * x' e ∧ 1024 * x' e ≤ ((fld Z e / 4096 : ℕ) : ℝ) := fun e he => by
    obtain ⟨b1, b2⟩ := box e he
    refine ⟨b1, b2.elim (fun b2 => ?_) id⟩
    have ed : ∃ x u : Fin N, A.edge (s x) (s u) ∧ x' e = xc c0 (ip h X s x u) := by
      obtain ⟨t, ht, k⟩ := m.edge he
      obtain ⟨d1, d2, d3⟩ := m.dart t ht
      have tr := Sh.tri (tq t) (List.mem_append_left _ (eH ▸ List.mem_map_of_mem ht))
      rcases k with rfl | rfl | rfl
      · exact ⟨_, _, tr.xu, d1.xe_eq h S.comm⟩
      · exact ⟨_, _, tr.uy, d2.xe_eq h S.comm⟩
      · exact ⟨_, _, tr.yx, d3.xe_eq h S.comm⟩
    obtain ⟨x, u, ed, ex⟩ := ed
    have := edge_lt h0 h1 S.toMetric ed
    rw [b2, ex]; unfold ip; push_cast; linarith
  have t := total_spec m.n32 hS (hP X A R g s sep S Sh) hx
  simp only [zero_add] at a
  push_cast at a t
  linarith
end Lines.Pair
#print axioms Lines.Pair.one_sound

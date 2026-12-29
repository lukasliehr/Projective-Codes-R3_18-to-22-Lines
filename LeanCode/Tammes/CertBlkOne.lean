import Tammes.CertBlk
import Tammes.CertBlkMap

/-! # Soundness of `Blk.one`: one certificate in the format of `Tammes/CertBlkK.lean` excludes one box

`one_sound` is the hypothesis `one_ok` of `Blk.run_sound`. What is needed from a case: tables that are `Good`, and `P = mkMp N F EL`, `mapOK N F EL = true`. -/

noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2)

/-! ### The numbers of a certificate -/
variable (C : Ct) (EL : List (ℕ × ℕ))
/-- weight of a vertex -/
def wv (x : ℕ) : ℤ := ((C.w >>> (15 * x) &&& 32767 : ℕ) : ℤ) - 16384
/-- the number of the edge -/
def Ev (x y : ℕ) : ℕ := leaf (eid EL x y) C.e
def sW (E : ℕ) : ℤ := if bit E 2147483648 = true then (eW E : ℤ) else -(eW E : ℤ)
def sq (E : ℕ) : ℤ := if bit E 8589934592 = true then (eq E : ℤ) else -(eq E : ℤ)
def sb (E o : ℕ) : ℤ := if (Nat.beq o 1 = true ↔ bit E 4294967296 = true) then (eb E : ℤ) else -(eb E : ℤ)
def n0v (x y : ℕ) : ℤ := sW (Ev C EL x y) - wv C x - wv C y
def nv (x y : ℕ) : ℤ := (en (Ev C EL x y) : ℤ)
def qv (x y : ℕ) : ℤ := sq (Ev C EL x y)
def bv (x y : ℕ) : ℤ := sb (Ev C EL x y) (dir x y)

theorem blt_no {x y : ℕ} (e : Nat.blt x y = false) : ¬ x < y := fun c => by
  have : Nat.blt x y = true := Nat.ble_eq_true_of_le c
  rw [e] at this; exact absurd this (by decide)
theorem dir_of {x y : ℕ} : dir x y = if x < y then 1 else 0 := by
  unfold dir
  cases e : Nat.blt x y with
  | true => rw [if_pos (by simpa using e)]
  | false => rw [if_neg (blt_no e)]
theorem eid_of {x y : ℕ} : eid EL x y = if x < y then pos x y EL else pos y x EL := by
  unfold eid
  cases e : Nat.blt x y with
  | true => rw [if_pos (by simpa using e)]
  | false => rw [if_neg (blt_no e)]
theorem eid_comm (x y : ℕ) : eid EL y x = eid EL x y := by
  rw [eid_of, eid_of]
  rcases lt_trichotomy x y with h | h | h
  · rw [if_neg (by omega), if_pos h]
  · subst h; rfl
  · rw [if_pos h, if_neg (by omega)]
theorem Ev_comm (x y : ℕ) : Ev C EL y x = Ev C EL x y := by unfold Ev; rw [eid_comm]
theorem bv_anti (x y : ℕ) (h : x ≠ y) : bv C EL y x = - bv C EL x y := by
  unfold bv sb
  rw [Ev_comm, dir_of, dir_of]
  rcases lt_or_gt_of_ne h with c | c
  · rw [if_neg (show ¬ y < x by omega), if_pos c, show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
  · rw [if_pos c, if_neg (show ¬ x < y by omega), show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]
    cases bit (Ev C EL x y) 4294967296 <;> simp
theorem co_eq (x y : ℕ) : co (Ev C EL x y) (dir x y) = (wv C x + wv C y + n0v C EL x y, nv C EL x y, qv C EL x y, bv C EL x y) := by
  unfold n0v; rw [show wv C x + wv C y + (sW (Ev C EL x y) - wv C x - wv C y) = sW (Ev C EL x y) by ring]; rfl

theorem fld_eq (Z x y : ℕ) : Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix x y))) 16777215 = fld Z (ix x y) := by
  show Z >>> (24 * ix x y) &&& 16777215 = (Z >>> (24 * ix x y)) % 16777216
  rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
theorem fld_lt (Z j : ℕ) : fld Z j < 16777216 := Nat.mod_lt _ (by norm_num)

/-! ### Faces -/
variable {c0 : ℝ} {Ts : List (List Bk)}
theorem pick_spec {f : List Bk → Bool} : ∀ {Ts : List (List Bk)} {g : ℕ}, pick Ts f g = true → ∃ L ∈ Ts, f L = true
  | [], g, h => by have h : false = true := h; exact absurd h (by decide)
  | L :: Ts, 0, h => ⟨L, List.mem_cons_self .., h⟩
  | L :: Ts, g + 1, h => by
    have h : pick Ts f g = true := h
    obtain ⟨L', a, b⟩ := pick_spec h
    exact ⟨L', List.mem_cons_of_mem _ a, b⟩

/-- the three sides of the triple `t` are bounded by `M` -/
def Bd (c0 : ℝ) (Z : ℕ) (t : ℕ × ℕ × ℕ) (M : ℤ) : Prop :=
  BoxBound c0 (fld Z (ix t.1 t.2.1)) (fld Z (ix t.2.1 t.2.2)) (fld Z (ix t.2.2 t.1)) (co (Ev C EL t.1 t.2.1) (dir t.1 t.2.1)) (co (Ev C EL t.2.1 t.2.2) (dir t.2.1 t.2.2))
    (co (Ev C EL t.2.2 t.1) (dir t.2.2 t.1)) M

theorem faces_spec (HT : ∀ L ∈ Ts, ∃ m l d, Good c0 m l d L) {Z : ℕ} {f : ℕ → Bool} : ∀ (T : List (ℕ × ℕ × ℕ)) (B s : ℕ), faces Ts C.e Z f (T.map (mkFc EL)) B s = true →
    ∃ M : List ℤ, M.length = T.length ∧ (∀ p ∈ T.zip M, Bd C EL c0 Z p.1 p.2) ∧ ∃ a : ℕ, (a : ℤ) = M.sum + 17179869184 * T.length ∧ f (s + a) = true
  | [], B, s, h => ⟨[], rfl, by simp, 0, by simp, h⟩
  | t :: T, B, s, h => by
    have h : (force (Ev C EL t.1 t.2.1) fun E0 => force (Ev C EL t.2.1 t.2.2) fun E1 => force (Ev C EL t.2.2 t.1) fun E2 =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.1 t.2.1))) 16777215) fun f0 => force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.2.1 t.2.2))) 16777215) fun f1 =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix t.2.2 t.1))) 16777215) fun f2 =>
      force (Nat.land (Nat.shiftRight B 3) 34359738367) fun m =>
      and2 (pick Ts (fun L => face L E0 (dir t.1 t.2.1) E1 (dir t.2.1 t.2.2) E2 (dir t.2.2 t.1) m f0 f1 f2) (Nat.land B 7))
        (force (Nat.shiftRight B 38) fun B => force (Nat.add s m) fun s => faces Ts C.e Z f (T.map (mkFc EL)) B s)) = true := h
    simp only [fast_force, and2_iff, fld_eq] at h
    obtain ⟨h1, h2⟩ := h
    generalize Nat.land (Nat.shiftRight B 3) 34359738367 = m at h1 h2
    obtain ⟨L, hL, h1⟩ := pick_spec h1
    obtain ⟨m', l, d, G⟩ := HT L hL
    have b := face_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
    obtain ⟨M, e1, e2, a, e3, e4⟩ := faces_spec HT T _ _ h2
    refine ⟨((m : ℤ) - 17179869184) :: M, by simp [e1], ?_, m + a, ?_, ?_⟩
    · intro p hp
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact b
      · exact e2 p hp
    · push_cast [List.sum_cons, List.length_cons]; rw [e3]; ring
    · rw [← add_assoc]; exact e4

/-! ### Edges -/
theorem polAt_spec {E t : ℕ} {a b : ℕ} (h : polAt E (a + b) t = true) :
    0 ≤ (sW E - ((a : ℤ) - 16384) - ((b : ℤ) - 16384)) * 1048576 + (en E : ℤ) * (1024 * (t : ℤ)) + sq E * ((t : ℤ) * t) := by
  have h := Nat.le_of_ble_eq_true h
  simp only [Nat.add_eq, Nat.mul_eq, sel_eq] at h
  zify at h
  unfold sW sq
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linarith
theorem edge1_spec {E a b f : ℕ} (h : edge1 E (a + b) f = true) : polyOK (sW E - ((a : ℤ) - 16384) - ((b : ℤ) - 16384)) (en E) (sq E) f = true := by
  refine decide_eq_true ⟨.inl (Int.natCast_nonneg _), ?_⟩
  unfold edge1 at h
  cases e : and2 (bit E 8589934592) (Nat.ble (Nat.add (a + b) (sel (bit E 2147483648) 0 (eW E))) (Nat.add 32768 (sel (bit E 2147483648) (eW E) 0))) with
  | false =>
    rw [e] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    exact ⟨polAt_spec h1, polAt_spec h2⟩
  | true =>
    obtain ⟨h1, h2⟩ := and2_iff.mp e
    have h2 := Nat.le_of_ble_eq_true h2
    simp only [Nat.add_eq, sel_eq] at h2
    have n0 : 0 ≤ sW E - ((a : ℤ) - 16384) - ((b : ℤ) - 16384) := by unfold sW; split_ifs at h2 ⊢ <;> omega
    have q0 : 0 ≤ sq E := by unfold sq; rw [if_pos h1]; exact Int.natCast_nonneg _
    have en0 : (0 : ℤ) ≤ en E := Int.natCast_nonneg _
    constructor <;> positivity

theorem edges_spec {Z : ℕ} : ∀ (l : List (ℕ × ℕ)) (j : ℕ), edges C.w C.e Z (mkEc j l) = true → ∀ i, i < l.length →
    polyOK (sW (leaf (j + i) C.e) - wv C (nth (0, 0) l i).1 - wv C (nth (0, 0) l i).2) (en (leaf (j + i) C.e)) (sq (leaf (j + i) C.e)) (fld Z (ix (nth (0, 0) l i).1 (nth (0, 0) l i).2)) = true
  | [], _, _, i, hi => by simp at hi
  | p :: l, j, h, i, hi => by
    have h : and2 (force (leaf j C.e) fun E => force (Nat.add (Nat.land (Nat.shiftRight C.w (Nat.mul 15 p.1)) 32767) (Nat.land (Nat.shiftRight C.w (Nat.mul 15 p.2)) 32767)) fun V =>
      force (Nat.land (Nat.shiftRight Z (Nat.mul 24 (ix p.1 p.2))) 16777215) fun f => edge1 E V f) (edges C.w C.e Z (mkEc (j + 1) l)) = true := h
    simp only [fast_force, and2_iff, fld_eq] at h
    cases i with
    | zero => exact edge1_spec h.1
    | succ i => have := edges_spec l (j + 1) h.2 i (by simpa using hi); rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-! ### The sum -/
theorem sumW_spec (w N : ℕ) : ((sumW w N : ℕ) : ℤ) = (∑ x ∈ Finset.range N, (((w >>> (15 * x) &&& 32767 : ℕ) : ℤ) - 16384)) + 16384 * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have e : sumW w (N + 1) = sumW w N + (w >>> (15 * N) &&& 32767) := rfl
    rw [Finset.sum_range_succ, e]; push_cast; rw [ih]; ring
theorem total_spec {N n s : ℕ} (h : total C.w N n s = true) : gapOK (∑ x ∈ Finset.range N, wv C x) ((s : ℤ) - 17179869184 * n) = true := by
  refine decide_eq_true ?_
  have a := sumW_spec C.w N
  unfold total at h
  simp only [fast_force] at h
  change ((sumW C.w N : ℕ) : ℤ) = (∑ x ∈ Finset.range N, wv C x) + _ at a
  generalize (∑ x ∈ Finset.range N, wv C x) = w at *
  generalize sumW C.w N = A at *
  cases e : Nat.ble A (Nat.mul N 16384) with
  | true =>
    rw [e] at h
    have e : A ≤ N * 16384 := Nat.le_of_ble_eq_true e
    have h := Nat.le_of_ble_eq_true h
    simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le e
    rw [hx, Nat.add_sub_cancel_left] at h
    split_ifs with c <;> omega
  | false =>
    rw [e] at h
    have e : N * 16384 < A := by
      by_contra c
      rw [Nat.ble_eq_true_of_le (not_lt.mp c : A ≤ Nat.mul N 16384)] at e; exact absurd e (by decide)
    have h := Nat.le_of_ble_eq_true h
    simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
    obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_lt e
    rw [show A - N * 16384 = x + 1 by omega] at h
    rw [if_pos (by omega)]; omega

/-! ### The certificate -/
theorem side_nth {N x y : ℕ} (h : sideOK N EL x y = true) : x < N ∧ nth (0, 0) EL (eid EL x y) = (min x y, max x y) := by
  unfold sideOK at h
  simp only [and2_iff] at h
  obtain ⟨a, b, c⟩ := h
  exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_of_ble_eq_true a), Prod.ext (Nat.eq_of_beq_eq_true b) (Nat.eq_of_beq_eq_true c)⟩
theorem nth_len {α : Type} {z : α} : ∀ {l : List α} {i : ℕ}, nth z l i ≠ z → i < l.length
  | [], i, h => absurd rfl h
  | a :: l, 0, h => by simp
  | a :: l, i + 1, h => by have := nth_len (l := l) (i := i) h; simp only [List.length_cons]; omega

theorem dec_len : ∀ n F : ℕ, (dec n F).length = n
  | 0, _ => rfl
  | n + 1, F => congrArg Nat.succ (dec_len n (F >>> 15))
/-- **A certificate excludes a box.** -/
theorem one_sound (h0 : 0 ≤ c0) (h1 : c0 < 1) (HT : ∀ L ∈ Ts, ∃ m l d, Good c0 m l d L) {N : ℕ} [NeZero N] {F : ℕ} {EL : List (ℕ × ℕ)} {P : Mp} (hP : P = mkMp N F EL)
    (ok : mapOK N F EL = true) {C : Ct} {Z : ℕ} (h : one Ts N P C Z = true) (Y : Fin N → V) (s : Equiv.Perm (Fin N)) (sep : Sep c0 Y) :
    ¬ ∃ (A : Hull27.Atlas N) (R g : Fin N → Fin N → ℝ), A.Regular ∧ Metric A c0 Y R g ∧ Shows A s (triples N F) ∧ InX c0 (triples N F) Z (Y ∘ s) := by
  subst hP
  obtain ⟨hE, hF⟩ := and2_iff.mp h
  obtain ⟨-, ok⟩ := and2_iff.mp ok
  have ok := List.all_eq_true.mp ok
  simp only [and2_iff] at ok
  change ∀ t ∈ dec (2 * N - 4) F, _ at ok
  have hE : edges C.w C.e Z (mkEc 0 EL) = true := hE
  have hF : faces Ts C.e Z (total C.w N (2 * N - 4)) ((dec (2 * N - 4) F).map (mkFc EL)) C.m 0 = true := hF
  obtain ⟨M, e1, e2, a, e3, e4⟩ := faces_spec C EL HT _ _ _ hF
  have fv {x : ℕ} (hx : x < N) : ((fin N x : Fin N) : ℕ) = x := Nat.mod_eq_of_lt hx
  have ln : (dec (2 * N - 4) F).length = 2 * N - 4 := dec_len _ _
  refine box_out h0 h1 (w := wv C) (n0 := n0v C EL) (n := nv C EL) (q := qv C EL) (b := bv C EL) (fun x u => by unfold n0v; rw [Ev_comm]; ring)
    (fun x u => by unfold nv; rw [Ev_comm]) (fun x u => by unfold qv; rw [Ev_comm]) (bv_anti C EL) (M := M) (by rw [e1, triples, List.length_map]) ?_ ?_ ?_ Y s sep
  · intro p hp
    rw [triples, List.zip_map_left] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨o1, o2, o3⟩ := ok _ (List.of_mem_zip hq).1
    have b := e2 q hq
    unfold Bd at b
    rw [co_eq, co_eq, co_eq] at b
    simp only [Prod.map_fst, Prod.map_snd, id, fv (side_nth EL o1).1, fv (side_nth EL o2).1, fv (side_nth EL o3).1]
    exact b
  · intro t ht p hp lt
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    obtain ⟨o1, o2, o3⟩ := ok q hq
    have key : ∀ x y, sideOK N EL x y = true → x < y → polyOK (n0v C EL x y) (nv C EL x y) (qv C EL x y) (fld Z (ix x y)) = true := by
      intro x y o c
      obtain ⟨-, e⟩ := side_nth EL o
      rw [min_eq_left c.le, max_eq_right c.le] at e
      have := edges_spec C EL 0 hE (eid EL x y) (nth_len (z := (0, 0)) (by rw [e]; intro z; have := (Prod.mk.inj z).2; omega))
      rw [zero_add, e] at this
      exact this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> simp only [fv (side_nth EL o1).1, fv (side_nth EL o2).1, fv (side_nth EL o3).1] at lt ⊢
    · exact key _ _ o1 lt
    · exact key _ _ o2 lt
    · exact key _ _ o3 lt
  · have := total_spec C e4
    rw [ln] at e3
    rwa [show (((0 + a : ℕ) : ℤ)) - 17179869184 * ((2 * N - 4 : ℕ) : ℤ) = M.sum by rw [zero_add, e3]; ring] at this
end Tammes.CertK.Blk

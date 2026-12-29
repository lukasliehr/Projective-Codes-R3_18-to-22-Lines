import Lines.CertPairHeadK
import Lines.CertPairAut

/-! # The fast test of the data of a map is sound

`headF_sound`: `headF C F EL SD MU = true` gives all facts about the map (`MapQ`) and the numerals of the certificates (`mkMq n F EL`). -/

noncomputable section
namespace Lines.Pair
open Tammes Tammes.CertK Tammes.CertK.Row Hull27
open Tammes.FaceK (force and2)
open Tammes.CertK.Blk (nth co Good blt_no)

theorem or2_iff {a b : Bool} : or2 a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [or2]
/-- the code of a dart -/
def cd2 (p : ℕ × ℕ) : ℕ := p.1 + 64 * p.2

/-! ### The edges -/
theorem edg_sound {n n2 L : ℕ} : ∀ (l : List (ℕ × ℕ)) (o w v A C D M : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool), edg n n2 L l o w v A C D M k = true →
    (∀ i < l.length, (nth (0, 0) l i).1 < (nth (0, 0) l i).2 % n ∧ (nth (0, 0) l i).2 < n2 ∧ o < cd2 (nth (0, 0) l i)) ∧
    (∀ i j, i < j → j < l.length → cd2 (nth (0, 0) l i) < cd2 (nth (0, 0) l j)) ∧
    k (A + w * lan 24 l.length fun i => (nth (0, 0) l i).1) (C + w * lan 24 l.length fun i => (nth (0, 0) l i).2) (D + w * lan 24 l.length fun i => tauN n (nth (0, 0) l i).2)
      (M + v * lan 20 l.length fun i => 2 ^ (L * (nth (0, 0) l i).1) + 2 ^ (L * ((nth (0, 0) l i).2 % n))) = true
  | [], o, w, v, A, C, D, M, k, e => ⟨fun i hi => absurd hi (by simp), fun i j _ hj => absurd hj (by simp), e⟩
  | p :: l, o, w, v, A, C, D, M, k, e => by
    have e : (force (Nat.mod p.2 n) fun m => force (Nat.add p.1 (Nat.mul 64 p.2)) fun c =>
      and2 (Nat.blt p.1 m) (and2 (Nat.blt p.2 n2) (and2 (Nat.blt o c)
        (force (Nat.add A (Nat.mul w p.1)) fun A => force (Nat.add C (Nat.mul w p.2)) fun C =>
         force (Nat.add D (Nat.mul w (tauN n p.2))) fun D =>
         force (Nat.add M (Nat.mul v (Nat.add (Nat.pow 2 (Nat.mul L p.1)) (Nat.pow 2 (Nat.mul L m))))) fun M =>
         force (Nat.mul w 16777216) fun w => force (Nat.mul v 1048576) fun v => edg n n2 L l c w v A C D M k)))) = true := e
    simp only [fast_force, and2_iff] at e
    obtain ⟨a, b, c, e⟩ := e
    obtain ⟨h1, h2, h3⟩ := edg_sound l _ _ _ _ _ _ _ k e
    have a : p.1 < p.2 % n := Nat.le_of_ble_eq_true a
    have b : p.2 < n2 := Nat.le_of_ble_eq_true b
    have c : o < cd2 p := Nat.le_of_ble_eq_true c
    refine ⟨fun i hi => ?_, fun i j ij hj => ?_, ?_⟩
    · cases i with
      | zero => exact ⟨a, b, c⟩
      | succ i => exact ⟨(h1 i (by simpa using hi)).1, (h1 i (by simpa using hi)).2.1, c.trans (h1 i (by simpa using hi)).2.2⟩
    · cases j with
      | zero => omega
      | succ j => cases i with
        | zero => exact (h1 j (by simpa using hj)).2.2
        | succ i => exact h2 i j (by omega) (by simpa using hj)
    · have q24 : (16777216 : ℕ) = 2 ^ 24 := by norm_num
      have q20 : (1048576 : ℕ) = 2 ^ 20 := by norm_num
      rw [← h3]
      show k (A + w * (p.1 + 2 ^ 24 * _)) (C + w * (p.2 + 2 ^ 24 * _)) (D + w * (tauN n p.2 + 2 ^ 24 * _)) (M + v * (2 ^ (L * p.1) + 2 ^ (L * (p.2 % n)) + 2 ^ 20 * _)) =
        k (A + w * p.1 + w * 16777216 * _) (C + w * p.2 + w * 16777216 * _) (D + w * tauN n p.2 + w * 16777216 * _) (M + v * (2 ^ (L * p.1) + 2 ^ (L * (p.2 % n))) + v * 1048576 * _)
      have z : ∀ A w x c r : ℕ, A + w * (x + c * r) = A + w * x + w * c * r := fun A w x c r => by ring
      rw [q24, q20, z, z, z, z]
      rfl

/-! ### The table of the darts -/
/-- the lane of the side `0` or `1` of the edge `(a, c)` -/
def vv0 (n : ℕ) (p : ℕ × ℕ) : ℕ := cd2 p + 4096 * cd2 (tauN n p.2, p.1 + n)
def vv1 (n : ℕ) (p : ℕ × ℕ) : ℕ := cd2 (p.2, p.1) + 4096 * cd2 (p.1 + n, tauN n p.2)
theorem dts_eq (n E : ℕ) (g : ℕ → ℕ × ℕ) : dts (2 ^ (24 * E)) (lanes 24 n E) (lan 24 E fun i => (g i).1) (lan 24 E fun i => (g i).2) (lan 24 E fun i => tauN n (g i).2) =
    lan 24 (E + E) fun p => if p < E then vv0 n (g p) else vv1 n (g (p - E)) := by
  rw [lan_app, lanes_eq]
  show ((lan 24 E fun i => (g i).1) + 64 * (lan 24 E fun i => (g i).2)) + (4096 * (lan 24 E fun i => tauN n (g i).2) + 262144 * ((lan 24 E fun i => (g i).1) + lan 24 E fun _ => n)) +
    2 ^ (24 * E) * ((lan 24 E fun i => (g i).2) + 64 * (lan 24 E fun i => (g i).1) + (4096 * ((lan 24 E fun i => (g i).1) + lan 24 E fun _ => n) + 262144 * (lan 24 E fun i => tauN n (g i).2))) = _
  have e0 : ((lan 24 E fun i => (g i).1) + 64 * (lan 24 E fun i => (g i).2)) + (4096 * (lan 24 E fun i => tauN n (g i).2) + 262144 * ((lan 24 E fun i => (g i).1) + lan 24 E fun _ => n)) =
      lan 24 E fun p => if p < E then vv0 n (g p) else vv1 n (g (p - E)) := by
    simp only [lan_mul, lan_add]
    refine lan_congr fun i hi => ?_
    rw [if_pos hi]; unfold vv0 cd2; ring
  have e1 : ((lan 24 E fun i => (g i).2) + 64 * (lan 24 E fun i => (g i).1)) + (4096 * ((lan 24 E fun i => (g i).1) + lan 24 E fun _ => n) + 262144 * (lan 24 E fun i => tauN n (g i).2)) =
      lan 24 E fun i => if E + i < E then vv0 n (g (E + i)) else vv1 n (g (E + i - E)) := by
    simp only [lan_mul, lan_add]
    refine lan_congr fun i _ => ?_
    rw [if_neg (by omega), Nat.add_sub_cancel_left]; unfold vv1 cd2; ring
  rw [e0, e1]

theorem pos_of {x y : ℕ} : ∀ {l : List (ℕ × ℕ)} {i : ℕ}, i < l.length → nth (0, 0) l i = (x, y) → (∀ j < i, nth (0, 0) l j ≠ (x, y)) → Tammes.CertK.Blk.pos x y l = i
  | [], i, hi, _, _ => absurd hi (by simp)
  | p :: l, i, hi, e, ne => by
    show (Bool.rec (Nat.succ (Tammes.CertK.Blk.pos x y l)) 0 (and2 (Nat.beq p.1 x) (Nat.beq p.2 y)) : ℕ) = i
    cases i with
    | zero =>
      have e : p = (x, y) := e
      rw [e, Nat.beq_refl, Nat.beq_refl]; rfl
    | succ i =>
      have : and2 (Nat.beq p.1 x) (Nat.beq p.2 y) = false := by
        rw [Bool.eq_false_iff]; intro k
        obtain ⟨a, b⟩ := and2_iff.mp k
        exact ne 0 (by omega) (Prod.ext (Nat.eq_of_beq_eq_true a) (Nat.eq_of_beq_eq_true b))
      rw [this]
      exact congrArg Nat.succ (pos_of (l := l) (i := i) (by simpa using hi) e fun j hj => ne (j + 1) (by omega))

/-- the facts about the list of the edges -/
structure EdgQ (n : ℕ) (EL : List (ℕ × ℕ)) : Prop where
  n32 : n ≤ 32
  n1 : 1 < n
  ed : ∀ i < EL.length, (nth (0, 0) EL i).1 < (nth (0, 0) EL i).2 % n ∧ (nth (0, 0) EL i).2 < 2 * n
  lt : ∀ i j, i < j → j < EL.length → cd2 (nth (0, 0) EL i) < cd2 (nth (0, 0) EL j)
def tabQ (n : ℕ) (EL : List (ℕ × ℕ)) : ℕ := lan 24 (EL.length + EL.length) fun p => if p < EL.length then vv0 n (nth (0, 0) EL p) else vv1 n (nth (0, 0) EL (p - EL.length))

theorem cd2_inj {x u a c : ℕ} (hx : x < 64) (ha : a < 64) (h : x + 64 * u = cd2 (a, c)) : x = a ∧ u = c := by unfold cd2 at h; simp only at h; omega
variable {n : ℕ} {EL : List (ℕ × ℕ)}
/-- the numbers of the sides that the kernel finds in the table are correct -/
theorem sidT_sound (Q : EdgQ n EL) {x u p : ℕ} (hx : x < 64) (hp : p < 2 * EL.length) (e : sidT (tabQ n EL) x u p = true) : DartQ n EL x u ∧ eidQ n EL x u < EL.length ∧
    p = eidQ n EL x u + EL.length * sidQ n x u := by
  have n32 := Q.n32
  have n1 := Q.n1
  unfold sidT at e
  simp only [fast_force, or2_iff] at e
  have tl : ∀ c, c < 2 * n → tauN n c < 2 * n := fun c hc => by rw [tauN_eq]; split_ifs <;> omega
  have lan1 : ∀ i < EL.length, (nth (0, 0) EL i).1 < n := fun i hi => (Q.ed i hi).1.trans (Nat.mod_lt _ (by omega))
  have b0 : ∀ a c : ℕ, a < 64 → c < 64 → cd2 (a, c) < 4096 := fun a c ha hc => by unfold cd2; simp only; omega
  have hv : (tabQ n EL >>> (24 * p)) &&& 16777215 = if p < EL.length then vv0 n (nth (0, 0) EL p) else vv1 n (nth (0, 0) EL (p - EL.length)) := by
    rw [show (16777215 : ℕ) = 2 ^ 24 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    refine lan_get (b := 24) (f := fun p => if p < EL.length then vv0 n (nth (0, 0) EL p) else vv1 n (nth (0, 0) EL (p - EL.length))) (fun i hi => ?_) (by omega)
    split_ifs with k
    · have := lan1 i k; have := (Q.ed i k).2; have := tl _ this
      have := b0 (nth (0, 0) EL i).1 (nth (0, 0) EL i).2 (by omega) (by omega)
      have := b0 (tauN n (nth (0, 0) EL i).2) ((nth (0, 0) EL i).1 + n) (by omega) (by omega)
      have q : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      show cd2 ((nth (0, 0) EL i).1, (nth (0, 0) EL i).2) + 4096 * _ < _; omega
    · have k : i - EL.length < EL.length := by omega
      have := lan1 _ k; have := (Q.ed _ k).2; have := tl _ this
      have := b0 (nth (0, 0) EL (i - EL.length)).2 (nth (0, 0) EL (i - EL.length)).1 (by omega) (by omega)
      have := b0 ((nth (0, 0) EL (i - EL.length)).1 + n) (tauN n (nth (0, 0) EL (i - EL.length)).2) (by omega) (by omega)
      have q : (2 : ℕ) ^ 24 = 16777216 := by norm_num
      unfold vv1; omega
  have e : ((tabQ n EL >>> (24 * p)) &&& 16777215) &&& 4095 = x + 64 * u ∨ ((tabQ n EL >>> (24 * p)) &&& 16777215) >>> 12 = x + 64 * u := e.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  rw [hv, show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] at e
  -- the edge `i` with the canonical form of the dart
  have fin : ∀ i s, i < EL.length → p = i + EL.length * s → canQ n x u = nth (0, 0) EL i → sidQ n x u = s → x < 2 * n → u < 2 * n → x % n ≠ u % n →
      DartQ n EL x u ∧ eidQ n EL x u < EL.length ∧ p = eidQ n EL x u + EL.length * sidQ n x u := fun i s hi hp' hc hs lx lu ne => by
    have ei : eidQ n EL x u = i := by
      unfold eidQ
      refine pos_of hi (by rw [hc]) fun j hj k => ?_
      have := Q.lt j i hj hi
      rw [k, ← hc] at this; exact lt_irrefl _ this
    exact ⟨⟨lx, lu, ne, by rw [ei]; exact hi, by rw [ei, hc]⟩, by rw [ei]; exact hi, by rw [ei, hs]; exact hp'⟩
  by_cases k : p < EL.length
  · rw [if_pos k] at e
    have h1 := lan1 p k
    obtain ⟨h2, h3⟩ := Q.ed p k
    have hE : nth (0, 0) EL p = ((nth (0, 0) EL p).1, (nth (0, 0) EL p).2) := rfl
    generalize (nth (0, 0) EL p).1 = a at *
    generalize (nth (0, 0) EL p).2 = c at *
    have ht := tl c h3
    have c0 : vv0 n (nth (0, 0) EL p) = cd2 (a, c) + 4096 * cd2 (tauN n c, a + n) := by rw [hE]; rfl
    have l0 := b0 a c (by omega) (by omega)
    rw [c0] at e
    have md : c % n = if c < n then c else c - n := by
      split_ifs with q
      · exact Nat.mod_eq_of_lt q
      · rw [show c = c - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have am : a % n = a := Nat.mod_eq_of_lt h1
    rcases e with e | e
    · obtain ⟨rfl, rfl⟩ := cd2_inj (a := a) (c := c) hx (by omega) (by rw [← e]; norm_num; omega)
      refine fin p 0 k (by omega) ?_ ?_ (by omega) h3 (by omega)
      · rw [canQ_eq, am, if_pos h2, hE]; unfold kz; rw [if_pos h1, md]; congr 1; split_ifs <;> omega
      · rw [sidQ_eq, am, if_pos h2, if_pos h1]
    · obtain ⟨rfl, rfl⟩ := cd2_inj (a := tauN n c) (c := a + n) hx (by omega) (by rw [← e]; norm_num; omega)
      have am' : (a + n) % n = a := by rw [Nat.add_mod_right, am]
      have cm' : tauN n c % n = c % n := by rw [tauN_eq, md]; split_ifs with q <;> [rw [Nat.add_mod_right, Nat.mod_eq_of_lt q]; exact Nat.mod_eq_of_lt (by omega)]
      refine fin p 0 k (by omega) ?_ ?_ ht (by omega) (by omega)
      · rw [canQ_eq, am', cm', if_neg (by omega), hE]; unfold kz; rw [md, tauN_eq]; congr 1; split_ifs <;> omega
      · rw [sidQ_eq, am', cm', if_neg (by omega), if_neg (by omega)]
  · rw [if_neg k] at e
    have k' : p - EL.length < EL.length := by omega
    have h1 := lan1 _ k'
    obtain ⟨h2, h3⟩ := Q.ed _ k'
    have hE : nth (0, 0) EL (p - EL.length) = ((nth (0, 0) EL (p - EL.length)).1, (nth (0, 0) EL (p - EL.length)).2) := rfl
    generalize (nth (0, 0) EL (p - EL.length)).1 = a at *
    generalize (nth (0, 0) EL (p - EL.length)).2 = c at *
    have ht := tl c h3
    have c0 : vv1 n (nth (0, 0) EL (p - EL.length)) = cd2 (c, a) + 4096 * cd2 (a + n, tauN n c) := by rw [hE]; rfl
    have l0 := b0 c a (by omega) (by omega)
    rw [c0] at e
    have md : c % n = if c < n then c else c - n := by
      split_ifs with q
      · exact Nat.mod_eq_of_lt q
      · rw [show c = c - n + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have am : a % n = a := Nat.mod_eq_of_lt h1
    rcases e with e | e
    · obtain ⟨rfl, rfl⟩ := cd2_inj (a := c) (c := a) hx (by omega) (by rw [← e]; norm_num; omega)
      refine fin (p - EL.length) 1 k' (by omega) ?_ ?_ h3 (by omega) (by omega)
      · rw [canQ_eq, am, if_neg (by omega), hE]; unfold kz; rw [if_pos h1, md]; congr 1; split_ifs <;> omega
      · rw [sidQ_eq, am, if_neg (by omega), if_pos h1]
    · obtain ⟨rfl, rfl⟩ := cd2_inj (a := a + n) (c := tauN n c) hx (by omega) (by rw [← e]; norm_num; omega)
      have am' : (a + n) % n = a := by rw [Nat.add_mod_right, am]
      have cm' : tauN n c % n = c % n := by rw [tauN_eq, md]; split_ifs with q <;> [rw [Nat.add_mod_right, Nat.mod_eq_of_lt q]; exact Nat.mod_eq_of_lt (by omega)]
      refine fin (p - EL.length) 1 k' (by omega) ?_ ?_ (by omega) ht (by omega)
      · rw [canQ_eq, am', cm', if_pos h2, hE]; unfold kz; rw [md, tauN_eq]; congr 1; split_ifs <;> omega
      · rw [sidQ_eq, am', cm', if_pos h2, if_neg (by omega)]

/-! ### The faces -/
/-- the numbers of the sides in one list -/
def sidesD : List (ℕ × ℕ × ℕ) → List ℕ
  | [] => []
  | p :: l => p.1 :: p.2.1 :: p.2.2 :: sidesD l
theorem sidesD_len : ∀ l : List (ℕ × ℕ × ℕ), (sidesD l).length = 3 * l.length
  | [] => rfl
  | p :: l => by show (sidesD l).length + 1 + 1 + 1 = 3 * (l.length + 1); rw [sidesD_len l]; ring
/-- all sides are found in the table -/
def Sds (T : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → Prop
  | [], _ => True
  | p :: l, F => (sidT T (F % 64) (F >>> 6 % 64) p.1 = true ∧ sidT T (F >>> 6 % 64) (F >>> 12 % 64) p.2.1 = true ∧ sidT T (F >>> 12 % 64) (F % 64) p.2.2 = true) ∧ Sds T l (F >>> 18)
theorem fcs_sound {T full : ℕ} : ∀ (l : List (ℕ × ℕ × ℕ)) (F S : ℕ), fcs T full l F S = true → Sds T l F ∧ ∀ i, full.testBit i = (S.testBit i || decide (i ∈ sidesD l))
  | [], F, S, e => ⟨trivial, fun i => by have : S = full := Nat.eq_of_beq_eq_true e; subst this; simp [sidesD]⟩
  | p :: l, F, S, e => by
    have e : (force (Nat.mod F 64) fun x => force (Nat.mod (Nat.shiftRight F 6) 64) fun y => force (Nat.mod (Nat.shiftRight F 12) 64) fun z =>
      and2 (sidT T x y p.1) (and2 (sidT T y z p.2.1) (and2 (sidT T z x p.2.2)
        (force (Nat.lor (Nat.lor S (Nat.pow 2 p.1)) (Nat.lor (Nat.pow 2 p.2.1) (Nat.pow 2 p.2.2))) fun S => force (Nat.shiftRight F 18) fun F => fcs T full l F S)))) = true := e
    simp only [fast_force, and2_iff] at e
    obtain ⟨a, b, c, e⟩ := e
    obtain ⟨h1, h2⟩ := fcs_sound l _ _ e
    refine ⟨⟨⟨a, b, c⟩, h1⟩, fun i => ?_⟩
    rw [h2 i]
    have m : (i ∈ sidesD (p :: l)) ↔ (i = p.1 ∨ i = p.2.1 ∨ i = p.2.2) ∨ i ∈ sidesD l := by simp [sidesD, or_assoc]
    show (((S ||| 2 ^ p.1) ||| (2 ^ p.2.1 ||| 2 ^ p.2.2)).testBit i || _) = _
    have q : ∀ a, (a = i) ↔ (i = a) := fun a => eq_comm
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_iff, Nat.testBit_or, Nat.testBit_two_pow, m, q]
    tauto

theorem mkFqS_eq {E k : ℕ} {t p : ℕ × ℕ × ℕ} (h1 : eidQ n EL t.1 t.2.1 < E ∧ p.1 = eidQ n EL t.1 t.2.1 + E * sidQ n t.1 t.2.1) (h2 : eidQ n EL t.2.1 t.2.2 < E ∧ p.2.1 = eidQ n EL t.2.1 t.2.2 + E * sidQ n t.2.1 t.2.2)
    (h3 : eidQ n EL t.2.2 t.1 < E ∧ p.2.2 = eidQ n EL t.2.2 t.1 + E * sidQ n t.2.2 t.1) : mkFq n E EL k t = mkFqS E k p := by
  unfold mkFqS
  simp only [fast_force]
  have r : ∀ {a b c : ℕ}, a < E ∧ b = a + E * c → Nat.mod b E = a := fun {a b c} h => by rw [h.2]; exact (Nat.add_mul_mod_self_left ..).trans (Nat.mod_eq_of_lt h.1)
  rw [r h1, r h2, r h3, h1.2, h2.2, h3.2]; rfl
theorem faces_of (Q : EdgQ n EL) : ∀ (l : List (ℕ × ℕ × ℕ)) (F : ℕ), Sds (tabQ n EL) l F → (∀ i ∈ sidesD l, i < 2 * EL.length) →
    sidesQ n EL.length EL (decQ l.length F) = sidesD l ∧ (∀ t ∈ decQ l.length F, DartQ n EL t.1 t.2.1 ∧ DartQ n EL t.2.1 t.2.2 ∧ DartQ n EL t.2.2 t.1) ∧
      ∀ k, mkG n EL.length EL k (decQ l.length F) = mkGS EL.length k l
  | [], F, _, _ => ⟨rfl, fun t ht => absurd ht List.not_mem_nil, fun k => rfl⟩
  | p :: l, F, e, hp => by
    obtain ⟨⟨a, b, c⟩, e⟩ := e
    obtain ⟨h1, h2, h3⟩ := faces_of Q l _ e fun i hi => hp i (by simp [sidesD, hi])
    obtain ⟨a1, a2, a3⟩ := sidT_sound Q (Nat.mod_lt _ (by norm_num)) (hp p.1 (by simp [sidesD])) a
    obtain ⟨b1, b2, b3⟩ := sidT_sound Q (Nat.mod_lt _ (by norm_num)) (hp p.2.1 (by simp [sidesD])) b
    obtain ⟨c1, c2, c3⟩ := sidT_sound Q (Nat.mod_lt _ (by norm_num)) (hp p.2.2 (by simp [sidesD])) c
    refine ⟨?_, fun t ht => ?_, fun k => ?_⟩
    · show (eidQ n EL (F % 64) (F >>> 6 % 64) + EL.length * sidQ n (F % 64) (F >>> 6 % 64)) :: (eidQ n EL (F >>> 6 % 64) (F >>> 12 % 64) + EL.length * sidQ n (F >>> 6 % 64) (F >>> 12 % 64)) ::
        (eidQ n EL (F >>> 12 % 64) (F % 64) + EL.length * sidQ n (F >>> 12 % 64) (F % 64)) :: sidesQ n EL.length EL (decQ l.length (F >>> 18)) = p.1 :: p.2.1 :: p.2.2 :: sidesD l
      rw [h1, ← a3, ← b3, ← c3]
    · rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨a1, b1, c1⟩
      · exact h2 t ht
    · show mkFq n EL.length EL k (F % 64, F >>> 6 % 64, F >>> 12 % 64) :: mkG n EL.length EL (k + 1) (decQ l.length (F >>> 18)) = mkFqS EL.length k p :: mkGS EL.length (k + 1) l
      rw [h3, mkFqS_eq ⟨a2, a3⟩ ⟨b2, b3⟩ ⟨c2, c3⟩]

/-! ### The lanes of the vertices -/
theorem lan_sm (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), lan b n f = ∑ i ∈ Finset.range n, 2 ^ (b * i) * f i
  | 0, f => rfl
  | n + 1, f => by
    show f 0 + 2 ^ b * lan b n (fun i => f (i + 1)) = _
    rw [lan_sm b n, Finset.sum_range_succ', Finset.mul_sum, Nat.mul_zero, pow_zero, one_mul, add_comm]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [show b * (i + 1) = b + b * i by ring, pow_add]; ring
theorem ind_eq (x u : ℕ) : ind x u = if x = u then 1 else 0 := by
  unfold ind
  cases a : Nat.beq x u
  · rw [if_neg (Nat.ne_of_beq_eq_false a)]
  · rw [if_pos (Nat.eq_of_beq_eq_true a)]
theorem lan_swap {L E n : ℕ} {a c : ℕ → ℕ} (h : ∀ i < E, a i < n ∧ c i < n) :
    (lan 20 E fun i => 2 ^ (L * a i) + 2 ^ (L * c i)) = lan L n fun u => lan 20 E fun i => ind (a i) u + ind (c i) u := by
  rw [lan_sm, lan_sm]
  simp only [lan_sm, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := h i (Finset.mem_range.mp hi)
  have key : ∀ x < n, ∑ u ∈ Finset.range n, 2 ^ (L * u) * (2 ^ (20 * i) * ind x u) = 2 ^ (20 * i) * 2 ^ (L * x) := fun x hx => by
    rw [Finset.sum_eq_single x (fun u _ ne => by rw [ind_eq, if_neg (Ne.symm ne)]; ring) (fun k => absurd (Finset.mem_range.mpr hx) k), ind_eq, if_pos rfl]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [key _ h1, key _ h2]
theorem digs_mus {L : ℕ} (l : List (ℕ × ℕ)) (lt : ∀ u, mu u l < 2 ^ L) : ∀ (MU : List ℕ) (a : ℕ), digs (2 ^ L) MU (lan L MU.length fun i => mu (a + i) l) = true → MU = mus l a MU.length
  | [], a, _ => rfl
  | u :: MU, a, e => by
    have e : and2 (Nat.beq (Nat.mod (mu (a + 0) l + 2 ^ L * lan L MU.length fun i => mu (a + (i + 1)) l) (2 ^ L)) u)
      (force (Nat.div (mu (a + 0) l + 2 ^ L * lan L MU.length fun i => mu (a + (i + 1)) l) (2 ^ L)) (digs (2 ^ L) MU)) = true := e
    rw [fast_force, and2_iff] at e
    obtain ⟨e1, e2⟩ := e
    have e1 : (mu (a + 0) l + 2 ^ L * lan L MU.length fun i => mu (a + (i + 1)) l) % 2 ^ L = u := Nat.eq_of_beq_eq_true e1
    have e2 : digs (2 ^ L) MU ((mu (a + 0) l + 2 ^ L * lan L MU.length fun i => mu (a + (i + 1)) l) / 2 ^ L) = true := e2
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt _)] at e1
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos L), Nat.div_eq_of_lt (lt _), zero_add] at e2
    have := digs_mus l lt MU (a + 1) (by rw [← e2]; congr 1; exact lan_congr fun i _ => by rw [show a + (i + 1) = a + 1 + i by ring])
    show u :: MU = mu a l :: mus l (a + 1) MU.length
    rw [← this, ← e1]; rfl
theorem nth_absE : ∀ (EL : List (ℕ × ℕ)) (i : ℕ), i < EL.length → nth (0, 0) (absE n EL) i = ((nth (0, 0) EL i).1, (nth (0, 0) EL i).2 % n)
  | [], i, hi => absurd hi (by simp)
  | p :: l, 0, _ => rfl
  | p :: l, i + 1, hi => nth_absE l i (by simpa using hi)
theorem lenE_eq {α : Type} : ∀ (l : List α) (k : ℕ), lenE l k = true → l.length = k
  | [], k, e => (Nat.eq_of_beq_eq_true e).symm
  | a :: l, k, e => by
    have e : and2 (Nat.ble 1 k) (force (Nat.pred k) (lenE l)) = true := e
    rw [fast_force, and2_iff] at e
    have h1 : 1 ≤ k := Nat.le_of_ble_eq_true e.1
    have := lenE_eq l _ e.2
    have : l.length = k - 1 := this
    rw [List.length_cons]; omega

/-- **The fast test of the data of a map.** -/
theorem headF_sound {C : Cq} (eC : C = mkCq n) {F : ℕ} {SD : List (ℕ × ℕ × ℕ)} {MU : List ℕ} (e : headF C F EL SD MU = true) {G : List Fq} (eG : G = mkGS C.E 0 SD) :
    MapQ n F EL ∧ C.P G MU = mkMq n F EL := by
  subst eC eG
  unfold headF at e
  simp only [and2_iff] at e
  obtain ⟨⟨n32, n1⟩, lE, lS, lM, e⟩ := e
  have n32 : n ≤ 32 := Nat.le_of_ble_eq_true n32
  have n1 : 1 < n := Nat.le_of_ble_eq_true n1
  have lE : EL.length = 3 * n - 3 := lenE_eq _ _ lE
  have lS : SD.length = 2 * n - 2 := lenE_eq _ _ lS
  have lM : MU.length = n := lenE_eq _ _ lM
  obtain ⟨h1, h2, h3⟩ := edg_sound EL _ _ _ _ _ _ _ _ e
  rw [and2_iff, fast_force] at h3
  obtain ⟨h3, h4⟩ := h3
  simp only [zero_add, one_mul] at h3 h4
  have Q : EdgQ n EL := ⟨n32, n1, fun i hi => ⟨(h1 i hi).1, (h1 i hi).2.1⟩, h2⟩
  have lt : ∀ i < EL.length, (nth (0, 0) EL i).1 < n ∧ (nth (0, 0) EL i).2 % n < n := fun i hi => ⟨(Q.ed i hi).1.trans (Nat.mod_lt _ (by omega)), Nat.mod_lt _ (by omega)⟩
  -- the table
  have tE : dts (mkCq n).KE (mkCq n).K24 (lan 24 EL.length fun i => (nth (0, 0) EL i).1) (lan 24 EL.length fun i => (nth (0, 0) EL i).2) (lan 24 EL.length fun i => tauN (mkCq n).n (nth (0, 0) EL i).2) = tabQ n EL := by
    show dts (2 ^ (24 * (3 * n - 3))) (lanes 24 n (3 * n - 3)) _ _ _ = _
    rw [← lE]; exact dts_eq n EL.length fun i => nth (0, 0) EL i
  rw [tE] at h4
  obtain ⟨f1, f2⟩ := fcs_sound _ _ _ h4
  have full : (mkCq n).full = 2 ^ (2 * EL.length) - 1 := by rw [lE]; rfl
  have f2 : ∀ i, decide (i < 2 * EL.length) = decide (i ∈ sidesD SD) := fun i => by
    have := f2 i
    rwa [full, Nat.testBit_two_pow_sub_one, Nat.zero_testBit, Bool.false_or] at this
  obtain ⟨g1, g2, g3⟩ := faces_of Q SD F f1 fun i hi => by have := f2 i; rw [decide_eq_true hi] at this; exact of_decide_eq_true this
  rw [lS] at g1 g2 g3
  have nd : (sidesD SD).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    refine le_antisymm (Multiset.toFinset_card_le _) ?_
    rw [Multiset.coe_card, sidesD_len, lS, show 3 * (2 * n - 2) = (Finset.range (2 * EL.length)).card by rw [Finset.card_range, lE]; omega]
    refine Finset.card_le_card fun i hi => ?_
    have := f2 i
    rw [decide_eq_true (Finset.mem_range.mp hi)] at this
    simpa using of_decide_eq_true this.symm
  have m : MapQ n F EL := ⟨n32, n1, lE, fun i hi => ⟨(lt i hi).1, (Q.ed i hi).2, (Q.ed i hi).1⟩, g2, by rw [g1]; exact nd⟩
  refine ⟨m, ?_⟩
  -- the numerals `MU`
  have eM : MU = mus (absE n EL) 0 n := by
    have la : (absE n EL).length = EL.length := List.length_map ..
    have muE : ∀ u, mu u (absE n EL) = lan 20 EL.length fun i => ind (nth (0, 0) EL i).1 u + ind ((nth (0, 0) EL i).2 % n) u := fun u => by
      rw [mu_eq, la]; exact lan_congr fun i hi => by rw [nth_absE EL i hi]
    have ltm : ∀ u, mu u (absE n EL) < 2 ^ (20 * (3 * n - 3)) := fun u => by
      rw [muE, ← lE]
      refine lan_lt fun i _ => ?_
      rw [ind_eq, ind_eq]; split_ifs <;> norm_num
    have k := digs_mus (absE n EL) ltm MU 0 (by
      rw [← h3]
      show digs (2 ^ (20 * (3 * n - 3))) MU _ = digs (2 ^ (20 * (3 * n - 3))) MU _
      congr 1
      rw [lM]
      refine Eq.trans ?_ (lan_swap (L := 20 * (3 * n - 3)) (n := n) (a := fun i => (nth (0, 0) EL i).1) (c := fun i => (nth (0, 0) EL i).2 % n) lt).symm
      exact lan_congr fun u _ => by rw [zero_add, muE])
    rwa [lM] at k
  have g3 := g3 0
  show Mq.mk (mkGS (3 * n - 3) 0 SD) MU (lanes 20 1 (3 * n - 3)) (plc 0 (3 * n - 3)) (lanes 48 34359738367 (2 * n - 2)) (lanes 20 32767 n) (1 + 2 ^ (20 * (3 * n - 3))) (20 * (3 * n - 3)) (3 * n - 3) (2 * n - 2) n =
    Mq.mk (mkG n EL.length EL 0 (decQ (2 * n - 2) F)) (mus (absE n EL) 0 n) (lanes 20 1 EL.length) (plc 0 EL.length) (lanes 48 34359738367 (2 * n - 2)) (lanes 20 32767 n) (1 + 2 ^ (20 * EL.length)) (20 * EL.length)
      EL.length (2 * n - 2) n
  rw [g3, eM, lE]

/-! ### For the data files -/
variable {N : ℕ} (h : N = n + n) [NeZero N] {c0 : ℝ}
theorem autsF_sound {F : ℕ} {AU : List (ℕ × ℕ)} (m : MapQ n F EL) (q : autsF n F EL AU = true) : ∀ p ∈ AU, AutQ h F EL p.2 := by
  cases AU with
  | nil => exact fun p hp => absurd hp List.not_mem_nil
  | cons a l =>
    have q : autsQ n F EL (a :: l) = true := q
    unfold autsQ at q
    rw [fast_force, List.all_eq_true] at q
    refine fun p hp => autQ_sound h m (fun c hc => ?_) (q p hp)
    rcases fset_bit _ _ _ hc with k | k
    · simp at k
    · exact k
/-- the data of a map are correct -/
theorem MapC.ok {C : Cq} (c : MapC C) (eC : C = mkCq n) : MapQ n c.F c.EL ∧ c.P = mkMq n c.F c.EL ∧ (∀ p ∈ c.AU, AutQ h c.F c.EL p.2) ∧ c.E = c.EL.length ∧ C.Z = rootQ c.EL.length := by
  obtain ⟨m, e⟩ := headF_sound eC c.hd rfl
  have eE : C.E = c.EL.length := by rw [m.len]; exact congrArg Cq.E eC
  have eN : C.n = n := congrArg Cq.n eC
  exact ⟨m, c.hP.trans e, autsF_sound h m (by have := c.hA; rwa [eN] at this), c.cE.trans eE, by rw [← eE]; exact (congrArg Cq.Z eC).trans (congrArg rootQ (congrArg Cq.E eC).symm)⟩
/-- **What a certificate proves.** -/
theorem Cert.into {C : Cq} {T : T8} {PT : List (ℕ × ℕ × ℕ)} {Ex : List ℕ} (c : Cert C T PT Ex) (eC : C = mkCq n) (h0 : 0 ≤ c0) (h1 : c0 < 1) (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L)
    (hP : PathsOK h c0 c.M.F c.M.EL PT) : MapQ n c.M.F c.M.EL ∧ Into h c0 c.M.F c.M.EL (rootQ c.M.EL.length) Ex := by
  obtain ⟨m, eP, eA, eE, eZ⟩ := c.M.ok h eC
  refine ⟨m, ?_⟩
  have key : ∀ (k : ℕ) (W : List ℕ), Chn (one T PT c.M.P) c.M.E c.M.nA c.M.AU Ex k W → k = W.length ∧ ∀ Z ∈ W, Into h c0 c.M.F c.M.EL Z Ex := fun k W q => by
    induction q with
    | nil e => exact ⟨e, fun Z hZ X s _ K => ⟨Z, hZ, s, K⟩⟩
    | cons _ r ih =>
      refine ⟨congrArg Nat.succ ih.1, fun Z hZ => ?_⟩
      rcases List.mem_cons.mp hZ with rfl | hZ
      · exact fun X s sep K => by
          obtain ⟨Z', hZ', s', K'⟩ := into_of_run h h0 h1 HT m hP eP eA eE c.M.cA ih.1 r X s sep K
          exact ih.2 Z' hZ' X s' sep K'
      · exact ih.2 Z hZ
  rw [← eZ]; exact (key _ _ c.ch).2 _ (List.mem_cons_self ..)
/-- A tree without exits excludes the triangulation. -/
theorem Cert.out {C : Cq} {T : T8} (c : Cert C T [] []) (eC : C = mkCq n) (h0 : 0 ≤ c0) (h1 : c0 < 1) (HT : ∀ L ∈ T.L, ∃ m l d, Good c0 m l d L) : SOutL h c0 (full h (triQ N n c.M.F)) :=
  have k := c.into h eC h0 h1 HT (PathsOK.nil h c0 _ _)
  Into.out h h0 h1 k.1 k.2
end Lines.Pair
#print axioms Lines.Pair.Cert.into
#print axioms Lines.Pair.Cert.out

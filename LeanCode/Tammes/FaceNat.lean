import Tammes.FaceIv
import Tammes.FaceTabN

/-! # The checker with natural numbers gives the same numbers

`levelN`, `stripN`, `rowN` (`Tammes/FaceTabN.lean`) imply `levelOK`, `strip`, `row` (`Tammes/FaceTabK.lean`), for which the meaning is proved. -/
noncomputable section
namespace Tammes.FaceK

theorem fP_true {e : ℕ} {f : ℕ → Bool} (h : fP e f = true) : ∃ n, e = n + 1 ∧ f n = true := by
  rcases e with _ | n
  · cases h
  · exact ⟨n, rfl, h⟩

/-- `(a, r)` is the interval `I`; the number `m` has the offset `2^60` -/
structure E (a r : ℕ) (I : Iv) : Prop where
  m : I.m = (a : ℤ) - 1152921504606846976
  r : I.r = r

theorem add_m (x y : Iv) : (add x y).m = x.m + y.m := rfl
theorem add_r (x y : Iv) : (add x y).r = x.r + y.r := rfl
theorem sub_m (x y : Iv) : (sub x y).m = x.m - y.m := rfl
theorem sub_r (x y : Iv) : (sub x y).r = x.r + y.r := rfl
theorem scl_m (c : ℤ) (x : Iv) : (scl c x).m = c * x.m := rfl
theorem scl_r (c : ℤ) (x : Iv) : (scl c x).r = c.natAbs * x.r := rfl
theorem cst_m (c : ℤ) : (cst c).m = c * 1073741824 := rfl
theorem cst_r (c : ℤ) : (cst c).r = 0 := rfl
theorem abs2 : (2 : ℤ).natAbs = 2 := rfl
theorem abs4 : (4 : ℤ).natAbs = 4 := rfl

theorem shR (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
theorem shI (x : ℤ) (k : ℕ) : Int.shiftRight x k = x / 2 ^ k := by
  have := Int.shiftRight_eq_div_pow x k
  push_cast at this; exact this

theorem mulN_ok {a ra b rb : ℕ} {f : ℕ → ℕ → Bool} {x y : Iv} (h : mulN a ra b rb f = true) (hx : E a ra x) (hy : E b rb y) :
    ∃ m r, E m r (mul x y) ∧ f m r = true := by
  obtain ⟨m, e, h⟩ := fP_true h
  obtain ⟨r, e', h⟩ := fP_true h
  refine ⟨m, r, ⟨?_, ?_⟩, h⟩
  · show Int.shiftRight (x.m * y.m) 30 = _
    rw [shI, hx.m, hy.m]
    rw [shR] at e
    have key : ((a : ℤ) - 1152921504606846976) * ((b : ℤ) - 1152921504606846976) = ((a * b : ℕ) : ℤ) - 1152921504606846976 * (a + b) + 1329227995784915872903807060280344576 := by push_cast; ring
    rw [key]
    change (a * b + 1329227997022855912189187336253210624 - 1152921504606846976 * (a + b)) / 2 ^ 30 = m + 1 at e
    generalize a * b = p at *
    norm_num at e ⊢
    omega
  · show Nat.shiftRight (x.m.natAbs * y.r + x.r * (y.m.natAbs + y.r)) 30 + 2 = r
    change Nat.shiftRight ((a - 1152921504606846976 + (1152921504606846976 - a)) * rb + ra * ((b - 1152921504606846976 + (1152921504606846976 - b)) + rb)) 30 + 3 = r + 1 at e'
    have a1 : x.m.natAbs = a - 1152921504606846976 + (1152921504606846976 - a) := by rw [hx.m]; omega
    have a2 : y.m.natAbs = b - 1152921504606846976 + (1152921504606846976 - b) := by rw [hy.m]; omega
    rw [a1, a2, hx.r, hy.r]
    omega

theorem invN_ok {a r : ℕ} {f : ℕ → ℕ → Bool} {x : Iv} (h : invN a r f = true) (hx : E a r x) : pos x = true ∧ ∃ m s, E m s (inv x) ∧ f m s = true := by
  unfold invN at h
  rw [force_eq, and2_iff] at h
  obtain ⟨h0, h⟩ := h
  obtain ⟨m, e, h⟩ := fP_true h
  obtain ⟨s, e', h⟩ := fP_true h
  have h0 : r + 1 ≤ a - 1152921504606846976 := Nat.le_of_ble_eq_true h0
  have t : x.m.toNat = a - 1152921504606846976 := by rw [hx.m]; omega
  refine ⟨?_, m, s, ⟨?_, ?_⟩, h⟩
  · unfold pos; rw [leI_iff, hx.m, hx.r]
    show ((r + 1 : ℕ) : ℤ) ≤ _; omega
  · show ((1152921504606846976 / x.m.toNat : ℕ) : ℤ) = _
    rw [t]
    change 1152921504606846976 / (a - 1152921504606846976) + 1152921504606846977 = m + 1 at e
    omega
  · show 1152921504606846976 * x.r / (x.m.toNat * (x.m.toNat - x.r)) + 2 = s
    rw [t, hx.r]
    change 1152921504606846976 * r / ((a - 1152921504606846976) * (a - 1152921504606846976 - r)) + 3 = s + 1 at e'
    omega

/-- linear combinations -/
macro "lin" : tactic => `(tactic| (constructor <;> simp only [add_m, add_r, sub_m, sub_r, scl_m, scl_r, cst_m, cst_r, abs2, abs4, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at * <;> omega))

theorem sec4_ok {o or xp xpr x1 x1r x2 x2r o1 o1r o2 o2r : ℕ} {f} {O Xp X1 X2 O1 O2 : Iv} (h : sec4 o or xp xpr x1 x1r x2 x2r o1 o1r o2 o2r f = true)
    (ho : E o or O) (hp : E xp xpr Xp) (h1 : E x1 x1r X1) (h2 : E x2 x2r X2) (k1 : E o1 o1r O1) (k2 : E o2 o2r O2) :
    ∃ n nr q qr, f o2 o2r x2 x2r n nr q qr = true ∧ E n nr (add (add (mul X2 O) (scl 2 (mul X1 O1))) (mul (sub Xp (cst 1)) O2)) ∧
      E q qr (add (add (mul (scl 2 (add (mul X1 X1) (mul (sub Xp (cst 1)) X2))) O) (scl 4 (mul (sub Xp (cst 1)) (mul X1 O1)))) (mul (sub Xp (cst 1)) (mul (sub Xp (cst 1)) O2))) := by
  unfold sec4 at h
  obtain ⟨x, e, h⟩ := fP_true h
  have hx : E x xpr (sub Xp (cst 1)) := by obtain ⟨a, b⟩ := hp; lin
  obtain ⟨xo, xor, hxo, h⟩ := mulN_ok h hx k2
  obtain ⟨xx, xxr, hxx, h⟩ := mulN_ok h h1 k1
  obtain ⟨a, ar, ha, h⟩ := mulN_ok h h2 ho
  obtain ⟨n, en, h⟩ := fP_true h
  rw [force_eq] at h
  obtain ⟨b, br, hb, h⟩ := mulN_ok h h1 h1
  obtain ⟨c, cr, hc, h⟩ := mulN_ok h hx h2
  obtain ⟨w, ew, h⟩ := fP_true h
  have hw : E w (Nat.mul 2 (Nat.add br cr)) (scl 2 (add (mul X1 X1) (mul (sub Xp (cst 1)) X2))) := by clear en; obtain ⟨a1, a2⟩ := hb; obtain ⟨b1, b2⟩ := hc; lin
  obtain ⟨d, dr, hd, h⟩ := mulN_ok h hw ho
  obtain ⟨k, kr, hk, h⟩ := mulN_ok h hx hxx
  obtain ⟨g, gr, hg, h⟩ := mulN_ok h hx hxo
  obtain ⟨q, eq, h⟩ := fP_true h
  rw [force_eq] at h
  refine ⟨_, _, _, _, h, ?_, ?_⟩
  · clear hw ew eq; obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hxx; obtain ⟨c1, c2⟩ := hxo; lin
  · clear en ew; obtain ⟨a1, a2⟩ := hd; obtain ⟨b1, b2⟩ := hk; obtain ⟨c1, c2⟩ := hg; lin

/-- the data `L` belong to `M` -/
structure EL (L : LN) (M : Lv) : Prop where
  TQ : E L.TQ L.TQr M.TQ
  ps : E L.ps L.psr (mul M.p2 M.s)
  p2 : E L.p2 L.p2r M.p2
  ki : E L.ki L.kir M.ki
  z : E L.z L.zr M.z
  c1 : E L.c1 L.c1r M.c1
  zz : E L.zz L.zzr (scl 2 M.z2)
  mQ : E L.mQ L.mQr M.mQ
  w : E L.w L.wr (add (scl 3 (mul M.mQ M.mQ)) (cst (Int.mul M.μ M.μ)))

/-- the last three functions from `x + 1` and the derivatives of `om` -/
theorem sec3_ok {L : LN} {M : Lv} (HL : EL L M) {o or Ti Tir a2 a2r aP aPr o1 o1r o2 o2r : ℕ} {f} {O TI A2 AP O1 O2 : Iv} (h : sec3 L o or Ti Tir a2 a2r aP aPr o1 o1r o2 o2r f = true)
    (ho : E o or O) (ht : E Ti Tir TI) (h1 : E a2 a2r A2) (h2 : E aP aPr AP) (k1 : E o1 o1r O1) (k2 : E o2 o2r O2) :
    ∃ x2 x2r n nr q qr, f o2 o2r x2 x2r n nr q qr = true ∧ ∃ xp X1 X2, xp = mul M.TQ TI ∧ X1 = scl 2 (mul xp (add AP M.mQ)) ∧
      X2 = scl 2 (mul xp (add (add (sub (mul AP AP) A2) (scl 4 (mul AP M.mQ))) (add (scl 3 (mul M.mQ M.mQ)) (cst (Int.mul M.μ M.μ))))) ∧ E x2 x2r X2 ∧
      E n nr (add (add (mul X2 O) (scl 2 (mul X1 O1))) (mul (sub xp (cst 1)) O2)) ∧
      E q qr (add (add (mul (scl 2 (add (mul X1 X1) (mul (sub xp (cst 1)) X2))) O) (scl 4 (mul (sub xp (cst 1)) (mul X1 O1)))) (mul (sub xp (cst 1)) (mul (sub xp (cst 1)) O2))) := by
  unfold sec3 at h
  obtain ⟨xp, xpr, hp, h⟩ := mulN_ok h HL.TQ ht
  obtain ⟨u, e, h⟩ := fP_true h
  have hu : E u (Nat.add aPr L.mQr) (add AP M.mQ) := by obtain ⟨a1, a2⟩ := h2; obtain ⟨b1, b2⟩ := HL.mQ; lin
  clear e
  obtain ⟨v, vr, hv, h⟩ := mulN_ok h hp hu
  obtain ⟨x1, e, h⟩ := fP_true h
  rw [force_eq] at h
  have hx1 : E x1 (Nat.mul 2 vr) (scl 2 (mul (mul M.TQ TI) (add AP M.mQ))) := by obtain ⟨a1, a2⟩ := hv; lin
  clear e
  obtain ⟨a, ar, ha, h⟩ := mulN_ok h h2 h2
  obtain ⟨b, br, hb, h⟩ := mulN_ok h h2 HL.mQ
  obtain ⟨u', e, h⟩ := fP_true h
  rw [force_eq] at h
  have hu' : E u' (Nat.add (Nat.add (Nat.add ar a2r) (Nat.mul 4 br)) L.wr) (add (add (sub (mul AP AP) A2) (scl 4 (mul AP M.mQ))) (add (scl 3 (mul M.mQ M.mQ)) (cst (Int.mul M.μ M.μ)))) := by
    have hw := HL.w
    generalize add (scl 3 (mul M.mQ M.mQ)) (cst (Int.mul M.μ M.μ)) = W at *
    obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb; obtain ⟨c1, c2⟩ := h1; obtain ⟨d1, d2⟩ := hw; lin
  clear e
  obtain ⟨w, wr, hw, h⟩ := mulN_ok h hp hu'
  obtain ⟨x2, e, h⟩ := fP_true h
  rw [force_eq] at h
  have hx2 : E x2 (Nat.mul 2 wr) (scl 2 (mul (mul M.TQ TI) (add (add (sub (mul AP AP) A2) (scl 4 (mul AP M.mQ))) (add (scl 3 (mul M.mQ M.mQ)) (cst (Int.mul M.μ M.μ)))))) := by
    obtain ⟨a1, a2⟩ := hw; lin
  clear e
  obtain ⟨n, nr, q, qr, h, y, z⟩ := sec4_ok h ho hp hx1 hx2 k1 k2
  exact ⟨_, _, n, nr, q, qr, h, _, _, _, rfl, rfl, rfl, hx2, y, z⟩

theorem sec2_ok {L : LN} {M : Lv} (HL : EL L M) {P Pr A Ar H Hr Gi Gir PT PTr a2 a2r aT aTr : ℕ} {o or Ti Tir aP aPr : ℕ} {f} {Pi AI HI GI PTI A2 ATI : Iv}
    (h : sec2 L P Pr o or A Ar H Hr Gi Gir Ti Tir PT PTr a2 a2r aT aTr aP aPr f = true)
    (hP : E P Pr Pi) (hA : E A Ar AI) (hH : E H Hr HI) (hG : E Gi Gir GI) (hPT : E PT PTr PTI) (h2 : E a2 a2r A2) (hT : E aT aTr ATI) :
    ∃ o1 o1r o2 o2r, sec3 L o or Ti Tir a2 a2r aP aPr o1 o1r o2 o2r f = true ∧ E o1 o1r (mul (mul M.ki GI) (sub (mul Pi M.z) (mul ATI M.p2))) ∧
      E o2 o2r (mul (mul (mul M.ki GI) GI) (add (scl 2 (sub (mul (mul ATI M.z) (sub AI M.p2)) (mul (mul A2 PTI) (mul M.p2 M.s)))) (mul Pi (add (mul M.c1 HI) (scl 2 M.z2))))) := by
  unfold sec2 at h
  obtain ⟨k, kr, hk, h⟩ := mulN_ok h HL.ki hG
  obtain ⟨u, ur, hu, h⟩ := mulN_ok h h2 hPT
  obtain ⟨t1, t1r, ht1, h⟩ := mulN_ok h hu HL.ps
  obtain ⟨u, ur, hu, h⟩ := mulN_ok h hT HL.z
  obtain ⟨v, e, h⟩ := fP_true h
  have hv : E v (Nat.add Ar L.p2r) (sub AI M.p2) := by obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2⟩ := HL.p2; lin
  clear e
  obtain ⟨t2, t2r, ht2, h⟩ := mulN_ok h hu hv
  obtain ⟨u, ur, hu, h⟩ := mulN_ok h HL.c1 hH
  obtain ⟨u', e, h⟩ := fP_true h
  have hu' : E u' (Nat.add ur L.zzr) (add (mul M.c1 HI) (scl 2 M.z2)) := by
    have hw := HL.zz
    generalize scl 2 M.z2 = W at *
    obtain ⟨a1, a2⟩ := hu; obtain ⟨b1, b2⟩ := hw; lin
  clear e
  obtain ⟨t3, t3r, ht3, h⟩ := mulN_ok h hP hu'
  obtain ⟨w, wr, hw, h⟩ := mulN_ok h hk hG
  obtain ⟨v', e, h⟩ := fP_true h
  rw [force_eq] at h
  have hv' : E v' (Nat.add (Nat.mul 2 (Nat.add t2r t1r)) t3r) (add (scl 2 (sub (mul (mul ATI M.z) (sub AI M.p2)) (mul (mul A2 PTI) (mul M.p2 M.s)))) (mul Pi (add (mul M.c1 HI) (scl 2 M.z2)))) := by
    generalize mul (mul ATI M.z) (sub AI M.p2) = X at *
    generalize mul (mul A2 PTI) (mul M.p2 M.s) = Y at *
    generalize mul Pi (add (mul M.c1 HI) (scl 2 M.z2)) = Z at *
    obtain ⟨a1, a2⟩ := ht1; obtain ⟨b1, b2⟩ := ht2; obtain ⟨c1, c2⟩ := ht3; lin
  clear e
  obtain ⟨o2, o2r, ho2, h⟩ := mulN_ok h hw hv'
  obtain ⟨p, pr, hp, h⟩ := mulN_ok h hP HL.z
  obtain ⟨q, qr, hq, h⟩ := mulN_ok h hT HL.p2
  obtain ⟨w', e, h⟩ := fP_true h
  have hw' : E w' (Nat.add pr qr) (sub (mul Pi M.z) (mul ATI M.p2)) := by obtain ⟨a1, a2⟩ := hp; obtain ⟨b1, b2⟩ := hq; lin
  clear e
  obtain ⟨o1, o1r, ho1, h⟩ := mulN_ok h hk hw'
  exact ⟨o1, o1r, o2, o2r, h, ho1, ho2⟩

/-- `secN` gives the numbers of `second`. -/
theorem secN_ok {L : LN} {M : Lv} (HL : EL L M) {al alr P Pr o or : ℕ} {f} {al' P' o' : Iv} (h : secN L al alr P Pr o or f = true) (ha : E al alr al') (hP : E P Pr P') (ho : E o or o') :
    ∃ n1 r1 n2 r2 n3 r3 n4 r4 F1 F2 F3 F4, f n1 r1 n2 r2 n3 r3 n4 r4 = true ∧ E n1 r1 F1 ∧ E n2 r2 F2 ∧ E n3 r3 F3 ∧ E n4 r4 F4 ∧
      ∀ g : Iv → Iv → Iv → Iv → Bool, g F1 F2 F3 F4 = true → second M al' P' o' g = true := by
  unfold secN at h
  obtain ⟨A, Ar, hA, h⟩ := mulN_ok h hP hP
  rw [force_eq] at h
  have hT : E (Nat.add A 1073741824) Ar (add (cst 1) (mul P' P')) := by obtain ⟨a1, a2⟩ := hA; lin
  obtain ⟨H, e, h⟩ := fP_true h
  rw [force_eq] at h
  have hH : E H (Nat.add L.p2r Ar) (add M.p2 (mul P' P')) := by obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2⟩ := HL.p2; clear hT; lin
  clear e
  obtain ⟨p1, Gi, Gir, hG, h⟩ := invN_ok h hH
  obtain ⟨p2, Ti, Tir, hTi, h⟩ := invN_ok h hT
  obtain ⟨PT, PTr, hPT, h⟩ := mulN_ok h hP hT
  obtain ⟨a2, a2r, ha2, h⟩ := mulN_ok h ha ha
  obtain ⟨aT, aTr, haT, h⟩ := mulN_ok h ha hT
  obtain ⟨aP, aPr, haP, h⟩ := mulN_ok h ha hP
  obtain ⟨o1, o1r, o2, o2r, h, ho1, ho2⟩ := sec2_ok HL h hP hA hH hG hPT ha2 haT
  obtain ⟨x2, x2r, n, nr, q, qr, h, xp, X1, X2, e1, e2, e3, y1, y2, y3⟩ := sec3_ok HL h ho hTi ha2 haP ho1 ho2
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, ho2, y1, y2, y3, fun g hg => ?_⟩
  subst e1 e2 e3
  unfold second
  simp only [forceV_eq, invK, and2_iff]
  exact ⟨p1, p2, hg⟩

/-! ### Fields and tests -/
/-- the field `c` of the node `i`, with its offset -/
def raw (r i c : ℕ) : ℕ := Nat.land (Nat.shiftRight r (Nat.mul 40 (Nat.add 1 (Nat.add (Nat.mul 21 i) c)))) 1099511627775
theorem nd_raw (r i c : ℕ) : nd r i c = (raw r i c : ℤ) - 274877906944 := rfl

theorem land_mod (x k m : ℕ) (h : m = 2 ^ k - 1) : Nat.land x m = x % 2 ^ k := by rw [h]; exact Nat.and_two_pow_sub_one_eq_mod x k

set_option exponentiation.threshold 1000 in
theorem chunk_raw (r i c s : ℕ) (hs : s = 40 * c) (hc : c ≤ 20) : Nat.land (Nat.shiftRight (chunk r i) s) 1099511627775 = raw r i c := by
  have e : chunk r i = Nat.shiftRight r (Nat.add 40 (Nat.mul 840 i)) % 2 ^ 840 := land_mod _ 840 _ (by norm_num)
  unfold raw
  rw [e, land_mod _ 40 _ (by norm_num), land_mod _ 40 _ (by norm_num)]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_mod_two_pow, show ∀ x k : ℕ, Nat.shiftRight x k = x >>> k from fun _ _ => rfl, Nat.testBit_shiftRight, Nat.mul_eq, Nat.add_eq]
  by_cases hj : j < 40
  · simp only [hj, decide_true, Bool.true_and, show s + j < 840 by omega]
    congr 1; omega
  · simp [hj]
theorem chunk_raw0 (r i : ℕ) : Nat.land (chunk r i) 1099511627775 = raw r i 0 := chunk_raw r i 0 0 rfl (by omega)
theorem next_raw (r i : ℕ) : Nat.land (Nat.shiftRight r (Nat.mul 40 (Nat.add 22 (Nat.mul 21 i)))) 1099511627775 = raw r (Nat.add i 1) 0 := by
  unfold raw; congr 2; simp only [Nat.mul_eq, Nat.add_eq]; ring

theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

/-- the two bounds times `a²` -/
theorem bnd {m r a2 : ℕ} {F : Iv} (h : E m r F) :
    (Int.sub (Int.ofNat F.r) F.m) * (a2 : ℤ) ≤ (((r + 1152921504606846976 - m) * a2 : ℕ) : ℤ) ∧
    (Int.add (Int.ofNat F.r) F.m) * (a2 : ℤ) ≤ (((r + m - 1152921504606846976) * a2 : ℕ) : ℤ) := by
  obtain ⟨h1, h2⟩ := h
  rw [h1, h2]
  constructor
  · rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
    show (r : ℤ) - ((m : ℤ) - 1152921504606846976) ≤ _; omega
  · rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
    show (r : ℤ) + ((m : ℤ) - 1152921504606846976) ≤ _; omega

/-- the same in the form of the checker -/
theorem bnd' {m r a2 : ℕ} {F : Iv} (h : E m r F) :
    Int.mul (Int.sub (Int.ofNat F.r) F.m) (Int.ofNat a2) ≤ ((Nat.mul (Nat.sub (Nat.add r 1152921504606846976) m) a2 : ℕ) : ℤ) ∧
    Int.mul (Int.add (Int.ofNat F.r) F.m) (Int.ofNat a2) ≤ ((Nat.mul (Nat.sub (Nat.add r m) 1152921504606846976) a2 : ℕ) : ℤ) := by
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; exact bnd h

theorem lvN_ok {r i c s a2 m rr : ℕ} {F : Iv} (h : lvN (chunk r i) s a2 m rr = true) (hF : E m rr F) (hs : s = 40 * c) (hc : c + 1 ≤ 20) : lv2 r i c (Int.ofNat a2) F = true := by
  unfold lvN at h
  rw [and2_iff, ble_iff, ble_iff, chunk_raw r i c s hs (by omega), chunk_raw r i (c + 1) (Nat.add s 40) (by rw [hs]; simp only [Nat.add_eq]; ring) hc] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨b1, b2⟩ := bnd (a2 := a2) hF
  change (rr + 1152921504606846976 - m) * a2 + 2658455991569831745807614120560689152 ≤ raw r i c * 9671406556917033397649408 at h1
  change (rr + m - 1152921504606846976) * a2 + 2658455991569831745807614120560689152 ≤ raw r i (c + 1) * 9671406556917033397649408 at h2
  unfold lv2
  rw [and2_iff, and2_iff, and2_iff, leI_iff, leI_iff, leI_iff, leI_iff, nd_raw, nd_raw]
  change _ * (a2 : ℤ) ≤ ((raw r i c : ℤ) - 274877906944) * 9671406556917033397649408 ∧ _ * (a2 : ℤ) ≤ ((raw r i (c + 1) : ℤ) - 274877906944) * 9671406556917033397649408 ∧ _
  generalize (rr + 1152921504606846976 - m) * a2 = X at *
  generalize (rr + m - 1152921504606846976) * a2 = Y at *
  show _ ∧ _ ∧ 0 ≤ (raw r i c : ℤ) - 274877906944 ∧ 0 ≤ (raw r i (c + 1) : ℤ) - 274877906944
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- radius of `omr` -/
theorem omr_ok {m x o : ℕ} {P' K : Iv} {o' : ℤ} (h : E m x (mul P' K)) (ho : (o : ℤ) = o' + 1152921504606846976) : E o (Nat.add 1024 (Nat.mul 2 x)) (omr o' P' K) :=
  ⟨by show o' = _; omega, by show 1024 + 2 * (mul P' K).r = _; rw [h.r]; rfl⟩

theorem cellL_ok {L : LN} {M : Lv} (HL : EL L M) {al a2 r i : ℕ} {al' : Iv} (h : cellL L al a2 r i = true) (ha : E al 0 al') :
    (forceV (hull (nd r i 0) (nd r (Nat.add i 1) 0) 2) fun P => forceV (omr (nd r i 1) P M.ki) fun o => second M al' P o fun F1 F2 F3 F4 =>
      and2 (lv2 r i 13 (Int.ofNat a2) F1) (and2 (lv2 r i 15 (Int.ofNat a2) F2) (and2 (lv2 r i 17 (Int.ofNat a2) F3) (lv2 r i 19 (Int.ofNat a2) F4)))) = true := by
  unfold cellL at h
  rw [force_eq, force_eq, force_eq, chunk_raw0, next_raw] at h
  obtain ⟨P, e, h⟩ := fP_true h
  obtain ⟨Pr, e', h⟩ := fP_true h
  have hP : E P Pr (hull (nd r i 0) (nd r (Nat.add i 1) 0) 2) := by
    rw [nd_raw, nd_raw]
    generalize raw r i 0 = p at *
    generalize raw r (Nat.add i 1) 0 = q at *
    constructor
    · show Int.shiftRight (((p : ℤ) - 274877906944) + ((q : ℤ) - 274877906944)) 1 = _
      rw [shI]; rw [shR] at e
      change (p + q + 2305842459457880066) / 2 ^ 1 = P + 1 at e
      omega
    · show Nat.shiftRight (Int.natAbs (((q : ℤ) - 274877906944) - ((p : ℤ) - 274877906944))) 1 + 1 + 2 = Pr
      rw [shR] at e' ⊢
      change (p - q + (q - p)) / 2 ^ 1 + 4 = Pr + 1 at e'
      omega
  obtain ⟨m, x, hx, h⟩ := mulN_ok h hP HL.ki
  have ho : E (Nat.add (Nat.land (Nat.shiftRight (chunk r i) 40) 1099511627775) 1152921229728940032) (Nat.add 1024 (Nat.mul 2 x)) (omr (nd r i 1) (hull (nd r i 0) (nd r (Nat.add i 1) 0) 2) M.ki) :=
    omr_ok hx (by rw [chunk_raw r i 1 40 rfl (by omega), nd_raw]; show ((raw r i 1 + 1152921229728940032 : ℕ) : ℤ) = _; push_cast; ring)
  obtain ⟨n1, r1, n2, r2, n3, r3, n4, r4, F1, F2, F3, F4, t, h1, h2, h3, h4, key⟩ := secN_ok HL h ha hP ho
  rw [forceV_eq, forceV_eq]
  refine key _ ?_
  simp only [and2_iff] at t ⊢
  exact ⟨lvN_ok t.1 h1 rfl (by omega), lvN_ok t.2.1 h2 rfl (by omega), lvN_ok t.2.2.1 h3 rfl (by omega), lvN_ok t.2.2.2 h4 rfl (by omega)⟩

theorem maxN_eq' (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  rcases h : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun q => by rw [Nat.ble_eq_true_of_le q] at h; cases h
    show a = max a b; omega
  · have := Nat.le_of_ble_eq_true h
    show b = max a b; omega
theorem mx_eq (a b : ℕ) : mx a b = max a b := by show a + (b - a) = _; omega

theorem corN_ok {r n i c v B B' : ℕ} {bu bl : ℤ} (h : corN (raw r n v) (raw r n (5 + c)) (raw r n (6 + c)) (raw r i (13 + c)) (raw r i (14 + c)) B B' = true)
    (hB : bu ≤ B) (hB' : bl ≤ B') : corner r n i v c bu bl = true := by
  unfold corN at h
  rw [and2_iff, ble_iff, ble_iff] at h
  obtain ⟨h1, h2⟩ := h
  have su_eq : su r n i v c = (((raw r n (5 + c) : ℤ) - 274877906944) * 16384 - ((raw r n v : ℤ) - 274877906944 + 1024)) - ((raw r i (13 + c) : ℤ) - 274877906944) := rfl
  have sl_eq : sl r n i v (Nat.add c 1) = (((raw r n v : ℤ) - 274877906944) - 1024 - ((raw r n (6 + c) : ℤ) - 274877906944) * 16384) - ((raw r i (14 + c) : ℤ) - 274877906944) := by
    have e1 : 6 + c = 5 + (c + 1) := by ring
    have e2 : 14 + c = 13 + (c + 1) := by ring
    rw [e1, e2]; rfl
  unfold corner
  rw [and2_iff, and2_iff, and2_iff, leI_iff, leI_iff, leI_iff, leI_iff, su_eq, sl_eq]
  generalize raw r n v = V at *
  generalize raw r n (5 + c) = U at *
  generalize raw r n (6 + c) = W at *
  generalize raw r i (13 + c) = e at *
  generalize raw r i (14 + c) = e' at *
  change B + (V + e + 4503049871557632) * 9671406556917033397649408 ≤ U * 158456325028528675187087900672 at h1
  change B' + (W * 158456325028528675187087900672 + (e' + 1024) * 9671406556917033397649408) ≤ (V + 4503599627370496) * 9671406556917033397649408 at h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · show _ ≤ _ * (9671406556917033397649408 : ℤ); omega
  · show _ ≤ _ * (9671406556917033397649408 : ℤ); omega

theorem fourN_ok {r0 r1 i c v s u w a2 m rr : ℕ} {F : Iv} (h : fourN (chunk r0 i) (chunk r0 (Nat.add i 1)) (chunk r1 i) (chunk r1 (Nat.add i 1)) s u w a2 m rr = true) (hF : E m rr F)
    (hs : s = 40 * v) (hu : u = 40 * (5 + c)) (hw : w = 40 * (13 + c)) (hv : v ≤ 20) (hc : c ≤ 6) : four r0 r1 i v c (Int.ofNat a2) F = true := by
  unfold fourN at h
  have hu' : Nat.add u 40 = 40 * (6 + c) := by rw [hu]; simp only [Nat.add_eq]; ring
  have hw' : Nat.add w 40 = 40 * (14 + c) := by rw [hw]; simp only [Nat.add_eq]; ring
  rw [force_eq, force_eq, force_eq, force_eq, force_eq, force_eq] at h
  simp only [chunk_raw _ _ _ _ hs hv, chunk_raw _ _ _ _ hu (show 5 + c ≤ 20 by omega), chunk_raw _ _ _ _ hu' (show 6 + c ≤ 20 by omega), chunk_raw _ _ _ _ hw (show 13 + c ≤ 20 by omega),
    chunk_raw _ _ _ _ hw' (show 14 + c ≤ 20 by omega), and2_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2⟩ := bnd' (a2 := a2) hF
  unfold four
  rw [forceI_eq, forceI_eq, and2_iff, and2_iff, and2_iff]
  exact ⟨corN_ok h1 b1 b2, corN_ok h2 b1 b2, corN_ok h3 b1 b2, corN_ok h4 b1 b2⟩

theorem hullN_ok {a b c d : ℕ} {f : ℕ → ℕ → Bool} (h : hullN a b c d f = true) :
    ∃ m r, f m r = true ∧ E m r (hull4 ((a : ℤ) - 274877906944) ((b : ℤ) - 274877906944) ((c : ℤ) - 274877906944) ((d : ℤ) - 274877906944)) := by
  unfold hullN at h
  obtain ⟨m, e, h⟩ := fP_true h
  rw [force_eq] at h
  obtain ⟨r, e', h⟩ := fP_true h
  refine ⟨m, r, h, ?_⟩
  unfold hull4
  rw [forceI_eq]
  rw [shR] at e
  change (a + b + (c + d) + 4611684918915760132) / 2 ^ 2 = m + 1 at e
  have hm : Int.shiftRight (Int.add (Int.add ((a : ℤ) - 274877906944) ((b : ℤ) - 274877906944)) (Int.add ((c : ℤ) - 274877906944) ((d : ℤ) - 274877906944))) 2 = (m : ℤ) - 1152921504606846976 := by
    show Int.shiftRight (((a : ℤ) - 274877906944) + ((b : ℤ) - 274877906944) + (((c : ℤ) - 274877906944) + ((d : ℤ) - 274877906944))) 2 = _
    rw [shI]; omega
  rw [hm]
  refine ⟨rfl, ?_⟩
  have ds : ∀ x : ℕ, x = a ∨ x = b ∨ x = c ∨ x = d → Int.natAbs (Int.sub ((x : ℤ) - 274877906944) ((m : ℤ) - 1152921504606846976)) = dist x (Nat.sub m 1152921229728940032) := by
    intro x hx
    show Int.natAbs (((x : ℤ) - 274877906944) - ((m : ℤ) - 1152921504606846976)) = (x - (m - 1152921229728940032)) + ((m - 1152921229728940032) - x)
    clear e' h hm; omega
  show Nat.add 2 (maxN (maxN _ _) (maxN _ _)) = r
  rw [ds a (by simp), ds b (by simp), ds c (by simp), ds d (by simp), maxN_eq', maxN_eq', maxN_eq', ← mx_eq, ← mx_eq, ← mx_eq]
  change 3 + _ = r + 1 at e'
  show 2 + _ = r
  omega

theorem cellS_ok {L : LN} {M : Lv} (HL : EL L M) {a2 g r0 r1 i m : ℕ} (hg : g = Nat.mul m 1073741824) (h : cellS L a2 g r0 r1 i = true) :
    (forceV (hull4 (nd r0 i 0) (nd r0 (Nat.add i 1) 0) (nd r1 i 0) (nd r1 (Nat.add i 1) 0)) fun P => forceV (omr (nd r0 i 1) P M.ki) fun o =>
      forceV ⟨Int.mul (Int.sub (Int.ofNat (Nat.add (Nat.mul 6 i) 3)) (Int.ofNat (Nat.mul 2 m))) 536870912, 1610612736⟩ fun al =>
      second M al P o fun F1 F2 F3 F4 =>
      and2 (four r0 r1 i 1 0 (Int.ofNat a2) F1) (and2 (four r0 r1 i 2 2 (Int.ofNat a2) F2) (and2 (four r0 r1 i 3 4 (Int.ofNat a2) F3) (four r0 r1 i 4 6 (Int.ofNat a2) F4)))) = true := by
  unfold cellS at h
  rw [force_eq, force_eq, force_eq, force_eq, chunk_raw0, chunk_raw0, chunk_raw0, chunk_raw0] at h
  obtain ⟨P, Pr, h, hP⟩ := hullN_ok h
  rw [← nd_raw, ← nd_raw, ← nd_raw, ← nd_raw] at hP
  obtain ⟨al, e, h⟩ := fP_true h
  have ha : E al 1610612736 ⟨Int.mul (Int.sub (Int.ofNat (Nat.add (Nat.mul 6 i) 3)) (Int.ofNat (Nat.mul 2 m))) 536870912, 1610612736⟩ := by
    refine ⟨?_, rfl⟩
    show (((6 * i + 3 : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) * 536870912 = _
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at e hg
    omega
  obtain ⟨m', x, hx, h⟩ := mulN_ok h hP HL.ki
  have ho : E (Nat.add (Nat.land (Nat.shiftRight (chunk r0 i) 40) 1099511627775) 1152921229728940032) (Nat.add 1024 (Nat.mul 2 x)) (omr (nd r0 i 1) (hull4 (nd r0 i 0) (nd r0 (Nat.add i 1) 0) (nd r1 i 0) (nd r1 (Nat.add i 1) 0)) M.ki) :=
    omr_ok hx (by rw [chunk_raw r0 i 1 40 rfl (by omega), nd_raw]; show ((raw r0 i 1 + 1152921229728940032 : ℕ) : ℤ) = _; push_cast; ring)
  obtain ⟨n1, r1', n2, r2, n3, r3, n4, r4, F1, F2, F3, F4, t, h1, h2, h3, h4, key⟩ := secN_ok HL h ha hP ho
  rw [forceV_eq, forceV_eq, forceV_eq]
  refine key _ ?_
  simp only [and2_iff] at t ⊢
  exact ⟨fourN_ok t.1 h1 rfl rfl rfl (by omega) (by omega), fourN_ok t.2.1 h2 rfl rfl rfl (by omega) (by omega), fourN_ok t.2.2.1 h3 rfl rfl rfl (by omega) (by omega),
    fourN_ok t.2.2.2 h4 rfl rfl rfl (by omega) (by omega)⟩

/-! ### Levels and strips -/
theorem enc_ok {x : Iv} {f : ℕ → ℕ → Bool} (h : enc x f = true) : ∃ m r, E m r x ∧ f m r = true := by
  unfold enc at h
  rcases e : Int.add x.m 1152921504606846976 with n | n
  · rw [e] at h
    change force n (fun n => force x.r (f n)) = true at h
    rw [force_eq, force_eq] at h
    refine ⟨n, x.r, ⟨?_, rfl⟩, h⟩
    have e' : x.m + 1152921504606846976 = (n : ℤ) := e
    omega
  · rw [e] at h; cases h

theorem encL_ok {M : Lv} {f : LN → Bool} (h : encL M f = true) : ∃ L, EL L M ∧ f L = true := by
  unfold encL at h
  obtain ⟨_, _, h1, h⟩ := enc_ok h
  obtain ⟨_, _, h2, h⟩ := enc_ok h
  obtain ⟨_, _, h3, h⟩ := enc_ok h
  obtain ⟨_, _, h4, h⟩ := enc_ok h
  obtain ⟨_, _, h5, h⟩ := enc_ok h
  obtain ⟨_, _, h6, h⟩ := enc_ok h
  obtain ⟨_, _, h7, h⟩ := enc_ok h
  obtain ⟨_, _, h8, h⟩ := enc_ok h
  obtain ⟨_, _, h9, h⟩ := enc_ok h
  exact ⟨_, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h⟩

/-- `level` with a stronger function -/
theorem level_mono {G : Par} {Q κ : Iv} {μ : ℤ} {f g : Lv → Bool} (hfg : ∀ L, f L = true → g L = true) (h : level G Q κ μ f = true) : level G Q κ μ g = true := by
  unfold level at h ⊢
  simp only [forceV_eq, invK, and2_iff] at h ⊢
  exact ⟨h.1, h.2.1, hfg _ h.2.2⟩

theorem levelN_ok {G : Par} {r k : ℕ} (h : levelN G r k = true) : levelOK G r k = true := by
  unfold levelN at h; unfold levelOK
  rw [forceI_eq] at h ⊢
  refine level_mono (fun M hM => ?_) h
  obtain ⟨L, HL, hM⟩ := encL_ok hM
  rw [force_eq, force_eq] at hM
  rw [forceI_eq, forceV_eq, all_iff]
  intro i hi
  exact cellL_ok HL (all_iff.mp hM i hi) ⟨by
    show ((3 * k : ℕ) : ℤ) * 1073741824 = ((3 * k * 1073741824 + 1152921504606846976 : ℕ) : ℤ) - _
    push_cast; ring, rfl⟩

theorem levelsN_ok {G : Par} (l : List ℕ) : ∀ {k : ℕ}, levelsN G l k = true → levelsOK G l k = true := by
  induction l with
  | nil => intro k _; rfl
  | cons r l ih =>
    intro k h
    have h' : and2 (levelN G r k) (force (Nat.add k 1) (levelsN G l)) = true := h
    have : and2 (levelOK G r k) (force (Nat.add k 1) (levelsOK G l)) = true := by
      rw [and2_iff, force_eq] at h' ⊢
      exact ⟨levelN_ok h'.1, ih h'.2⟩
    exact this

theorem stripN_ok {G : Par} {r0 r1 : ℕ} (h : stripN G r0 r1 = true) : strip G r0 r1 = true := by
  unfold stripN at h; unfold strip
  rw [forceV_eq, forceV_eq] at h ⊢
  refine level_mono (fun M hM => ?_) h
  obtain ⟨L, HL, hM⟩ := encL_ok hM
  rw [force_eq, force_eq] at hM
  rw [forceI_eq, all_iff]
  intro i hi
  exact cellS_ok HL rfl (all_iff.mp hM i hi)

theorem stripsN_ok {G : Par} (l : List ℕ) : ∀ {r0 : ℕ}, stripsN G l r0 = true → strips G l r0 = true := by
  induction l with
  | nil => intro k _; rfl
  | cons r l ih =>
    intro r0 h
    have h' : and2 (stripN G r0 r) (stripsN G l r) = true := h
    have : and2 (strip G r0 r) (strips G l r) = true := by
      rw [and2_iff] at h' ⊢
      exact ⟨stripN_ok h'.1, ih h'.2⟩
    exact this

/-! ### Nodes -/
/-- a point of the unit circle with the offset `2^61` -/
structure EZ (x y e : ℕ) (z : Z) : Prop where
  c : z.c = (x : ℤ) - 2305843009213693952
  s : z.s = (y : ℤ) - 2305843009213693952
  e : z.e = e

theorem cmulN_ok {a c e b d g : ℕ} {f : ℕ → ℕ → ℕ → Bool} {z w : Z} (h : cmulN a c e b d g f = true) (hz : EZ a c e z) (hw : EZ b d g w) :
    ∃ x y r, EZ x y r (cmul z w) ∧ f x y r = true := by
  obtain ⟨x, e1, h⟩ := fP_true h
  obtain ⟨y, e2, h⟩ := fP_true h
  rw [force_eq] at h
  refine ⟨x, y, _, ⟨?_, ?_, ?_⟩, h⟩
  · show Int.shiftRight (z.c * w.c - z.s * w.s) 60 = _
    rw [shI, hz.c, hw.c, hz.s, hw.s]
    rw [shR] at e1
    have key : ((a : ℤ) - 2305843009213693952) * ((b : ℤ) - 2305843009213693952) - ((c : ℤ) - 2305843009213693952) * ((d : ℤ) - 2305843009213693952) = ((a * b : ℕ) : ℤ) - ((c * d : ℕ) : ℤ) + 2305843009213693952 * ((c : ℤ) + d) - 2305843009213693952 * ((a : ℤ) + b) := by push_cast; ring
    rw [key]
    change (a * b + 2305843009213693952 * (c + d) + 2658455991569831746960535625167536128 - (c * d + 2305843009213693952 * (a + b))) / 2 ^ 60 = x + 1 at e1
    generalize a * b = p at *
    generalize c * d = q at *
    norm_num at e1 ⊢
    omega
  · show Int.shiftRight (z.c * w.s + z.s * w.c) 60 = _
    rw [shI, hz.c, hw.c, hz.s, hw.s]
    rw [shR] at e2
    have key : ((a : ℤ) - 2305843009213693952) * ((d : ℤ) - 2305843009213693952) + ((c : ℤ) - 2305843009213693952) * ((b : ℤ) - 2305843009213693952) = ((a * d : ℕ) : ℤ) + ((c * b : ℕ) : ℤ) - 2305843009213693952 * ((a : ℤ) + b + (c + d)) + 10633823966279326983230456482242756608 := by push_cast; ring
    rw [key]
    change (a * d + c * b + 13292279957849158730190992107410292736 - 2305843009213693952 * (a + b + (c + d))) / 2 ^ 60 = y + 1 at e2
    generalize a * d = p at *
    generalize c * b = q at *
    norm_num at e2 ⊢
    omega
  · show Nat.add (Nat.add (Nat.add z.e w.e) (Nat.shiftRight (Nat.mul z.e w.e) 60)) 3 = _
    rw [hz.e, hw.e]

theorem nearN_ok {h m r w : ℕ} {I : Iv} (t : nearN h m r w = true) (hI : E m r I) : near ((h : ℤ) - 274877906944) I w = true := by
  unfold nearN at t; rw [ble_iff] at t
  change (h + 1152921229728940032 - m + (m - (h + 1152921229728940032))) + r ≤ w at t
  unfold near; rw [ble_iff, hI.m, hI.r]
  show Int.natAbs (((h : ℤ) - 274877906944) - ((m : ℤ) - 1152921504606846976)) + r ≤ w
  omega

theorem nodeB_ok {r i TQ TQr t A Ar v vr : ℕ} {Tq P2 V : Iv} {t' : ℤ} (h : nodeB (chunk r i) TQ TQr t A Ar v vr = true) (hT : E TQ TQr Tq) (hA : E A Ar P2) (hV : E v vr V) (ht : (t : ℤ) = t' + 1125899906842624) :
    (forceV ⟨Int.sub (Int.add V.m 562209904) (Int.shiftRight t' 10), Nat.add V.r 24⟩ fun O =>
      forceV (add (cst 1) P2) fun T => invK T fun Ti => forceV (sub (mul Tq Ti) (cst 1)) fun X => forceV (mul X O) fun N => forceV (mul X N) fun q =>
      and2 (near (nd r i 1) O 1024) (and2 (near (nd r i 2) X 1024) (and2 (near (nd r i 3) N 1024) (near (nd r i 4) q 1024)))) = true := by
  unfold nodeB at h
  obtain ⟨o, e, h⟩ := fP_true h
  rw [force_eq] at h
  have ho : E o (Nat.add vr 24) ⟨Int.sub (Int.add V.m 562209904) (Int.shiftRight t' 10), Nat.add V.r 24⟩ := by
    refine ⟨?_, by rw [hV.r]⟩
    show V.m + 562209904 - Int.shiftRight t' 10 = _
    rw [shI, hV.m]
    rw [shR] at e
    change v + 1100073837681 - t / 2 ^ 10 = o + 1 at e
    omega
  have hT1 : E (Nat.add A 1073741824) Ar (add (cst 1) P2) := by obtain ⟨a1, a2⟩ := hA; lin
  obtain ⟨p, Ti, Tir, hTi, h⟩ := invN_ok h hT1
  obtain ⟨x, xr, hx, h⟩ := mulN_ok h hT hTi
  obtain ⟨x', e', h⟩ := fP_true h
  have hx' : E x' xr (sub (mul Tq (inv (add (cst 1) P2))) (cst 1)) := by obtain ⟨a, b⟩ := hx; clear e; lin
  obtain ⟨n, nr, hn, h⟩ := mulN_ok h hx' ho
  obtain ⟨q, qr, hq, h⟩ := mulN_ok h hx' hn
  rw [chunk_raw r i 1 40 rfl (by omega), chunk_raw r i 2 80 rfl (by omega), chunk_raw r i 3 120 rfl (by omega), chunk_raw r i 4 160 rfl (by omega), and2_iff, and2_iff, and2_iff] at h
  simp only [forceV_eq, invK, and2_iff]
  exact ⟨p, nearN_ok h.1 ho, nearN_ok h.2.1 hx', nearN_ok h.2.2.1 hn, nearN_ok h.2.2.2 hq⟩

theorem nodeA_ok {c TQ TQr t A Ar y yr : ℕ} {Y : Iv} (h : nodeA c TQ TQr t A Ar y yr = true) (hy : E y yr Y) {g : Iv → Bool} (hg : ∀ v vr V, nodeB c TQ TQr t A Ar v vr = true → E v vr V → g V = true) :
    Nat.ble (Nat.add (Int.natAbs Y.m) Y.r) 322122547 = true ∧
    (forceV (mul Y Y) fun y2 => forceV (add ⟨119304647, 1⟩ (mul ⟨-97612894, 1⟩ y2)) fun t => forceV (add ⟨-153391690, 1⟩ (mul t y2)) fun t => forceV (add ⟨214748364, 1⟩ (mul t y2)) fun t =>
      forceV (add ⟨-357913942, 1⟩ (mul t y2)) fun t => forceV (mul (add (cst 1) (mul t y2)) Y) g) = true := by
  unfold nodeA at h
  rw [and2_iff, ble_iff] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨?_, ?_⟩
  · rw [ble_iff, hy.m, hy.r]
    change (y - 1152921504606846976 + (1152921504606846976 - y)) + yr ≤ 322122547 at h0
    show Int.natAbs ((y : ℤ) - 1152921504606846976) + yr ≤ _; omega
  · obtain ⟨z, zr, hz, h⟩ := mulN_ok h hy hy
    obtain ⟨u, ur, hu, h⟩ := mulN_ok h (x := ⟨-97612894, 1⟩) ⟨by norm_num, rfl⟩ hz
    have k : E (Nat.add u 119304647) (Nat.add 1 ur) (add ⟨119304647, 1⟩ (mul ⟨-97612894, 1⟩ (mul Y Y))) := by obtain ⟨a, b⟩ := hu; lin
    obtain ⟨u, ur, hu, h⟩ := mulN_ok h k hz
    clear k
    obtain ⟨u', e, h⟩ := fP_true h
    have k : E u' (Nat.add 1 ur) (add ⟨-153391690, 1⟩ (mul (add ⟨119304647, 1⟩ (mul ⟨-97612894, 1⟩ (mul Y Y))) (mul Y Y))) := by obtain ⟨a, b⟩ := hu; lin
    clear e
    obtain ⟨u, ur, hu, h⟩ := mulN_ok h k hz
    generalize he1 : add ⟨-153391690, 1⟩ (mul (add ⟨119304647, 1⟩ (mul ⟨-97612894, 1⟩ (mul Y Y))) (mul Y Y)) = X1 at *
    have k' : E (Nat.add u 214748364) (Nat.add 1 ur) (add ⟨214748364, 1⟩ (mul X1 (mul Y Y))) := by obtain ⟨a, b⟩ := hu; clear k he1; lin
    obtain ⟨u, ur, hu, h⟩ := mulN_ok h k' hz
    generalize he : add ⟨214748364, 1⟩ (mul X1 (mul Y Y)) = X2 at *
    obtain ⟨u', e, h⟩ := fP_true h
    have k'' : E u' (Nat.add 1 ur) (add ⟨-357913942, 1⟩ (mul X2 (mul Y Y))) := by obtain ⟨a, b⟩ := hu; clear k k' he he1; lin
    clear e
    obtain ⟨u, ur, hu, h⟩ := mulN_ok h k'' hz
    generalize he' : add ⟨-357913942, 1⟩ (mul X2 (mul Y Y)) = X3 at *
    have k3 : E (Nat.add u 1073741824) ur (add (cst 1) (mul X3 (mul Y Y))) := by obtain ⟨a, b⟩ := hu; clear k k' k'' he he' he1; lin
    obtain ⟨v, vr, hv, h⟩ := mulN_ok h k3 hy
    simp only [forceV_eq]
    subst he'; subst he; subst he1
    exact hg _ _ _ h hv

theorem nodeN_ok {r i k w TQ TQr t x y e : ℕ} {κ Tq : Iv} {z : Z} {t' : ℤ} (h : nodeN (chunk r i) k w TQ TQr t x y e = true) (hk : E k 16 κ) (hw : E w 16 (sub (cst 1) κ))
    (hT : E TQ TQr Tq) (hz : EZ x y e z) (ht : (t : ℤ) = t' + 1125899906842624) : node r i κ Tq t' z = true := by
  unfold nodeN at h
  rw [force_eq, chunk_raw0, and2_iff, and2_iff, force_eq, and2_iff, force_eq] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  have hP : E (Nat.add (raw r i 0) 1152921229728940032) 2 ⟨nd r i 0, 2⟩ := ⟨by rw [nd_raw]; show _ = ((raw r i 0 + 1152921229728940032 : ℕ) : ℤ) - _; push_cast; ring, rfl⟩
  obtain ⟨A, Ar, hA, h⟩ := mulN_ok h hP hP
  obtain ⟨g, eg, h⟩ := fP_true h
  have hg : E g (Nat.add 16 Ar) (add κ (mul ⟨nd r i 0, 2⟩ ⟨nd r i 0, 2⟩)) := by obtain ⟨a1, a2⟩ := hA; obtain ⟨b1, b2⟩ := hk; clear h1 h2 h3; lin
  clear eg
  obtain ⟨p, g', gr, hg', h⟩ := invN_ok h hg
  obtain ⟨u, ur, hu, h⟩ := mulN_ok h hP hw
  obtain ⟨Y, Yr, hY, h⟩ := mulN_ok h hu hg'
  rw [ble_iff] at h1 h2 h3
  unfold node atn
  rw [forceI_eq, forceI_eq, forceI_eq, and2_iff, and2_iff, and2_iff]
  refine ⟨by rw [ble_iff, hz.e]; exact h1, ?_, ?_, ?_⟩
  · rw [leI_iff, hz.s]; omega
  · rw [ble_iff, nd_raw, hz.s, hz.c]
    show Int.natAbs (((raw r i 0 : ℤ) - 274877906944) * ((y : ℤ) - 2305843009213693952) - ((x : ℤ) - 2305843009213693952) * 1073741824) ≤ Int.toNat ((y : ℤ) - 2305843009213693952)
    obtain ⟨S, hS⟩ : ∃ S, y = S + 2305843009213693952 := ⟨y - 2305843009213693952, by omega⟩
    have e1 : Nat.sub y 2305843009213693952 = S := by rw [hS]; exact Nat.add_sub_cancel _ _
    rw [e1] at h3
    have e2 : (y : ℤ) - 2305843009213693952 = S := by rw [hS]; push_cast; ring
    rw [e2]
    change (raw r i 0 * S + 2475880078570760549798248448 - (274877906944 * S + x * 1073741824)) + ((274877906944 * S + x * 1073741824) - (raw r i 0 * S + 2475880078570760549798248448)) ≤ S at h3
    have e3 : ((raw r i 0 : ℤ) - 274877906944) * (S : ℤ) - ((x : ℤ) - 2305843009213693952) * 1073741824 = ((raw r i 0 * S : ℕ) : ℤ) - 274877906944 * S - ((x : ℤ) - 2305843009213693952) * 1073741824 := by push_cast; ring
    rw [e3]
    generalize raw r i 0 * S = q at *
    omega
  · simp only [invK, and2_iff]
    rw [forceV_eq, forceV_eq, and2_iff, forceV_eq, forceV_eq]
    refine ⟨p, ?_⟩
    have key := nodeA_ok h hY (g := fun v => and2 (Nat.ble (Nat.add (Int.natAbs (mul (mul ⟨nd r i 0, 2⟩ (sub (cst 1) κ)) (inv (add κ (mul ⟨nd r i 0, 2⟩ ⟨nd r i 0, 2⟩)))).m) (mul (mul ⟨nd r i 0, 2⟩ (sub (cst 1) κ)) (inv (add κ (mul ⟨nd r i 0, 2⟩ ⟨nd r i 0, 2⟩)))).r) 322122547)
      (forceV ⟨Int.sub (Int.add v.m 562209904) (Int.shiftRight t' 10), Nat.add v.r 24⟩ fun O =>
      forceV (add (cst 1) (mul ⟨nd r i 0, 2⟩ ⟨nd r i 0, 2⟩)) fun T => invK T fun Ti => forceV (sub (mul Tq Ti) (cst 1)) fun X => forceV (mul X O) fun N => forceV (mul X N) fun q =>
      and2 (near (nd r i 1) O 1024) (and2 (near (nd r i 2) X 1024) (and2 (near (nd r i 3) N 1024) (near (nd r i 4) q 1024))))) (fun v vr V hb hV => by
        rw [and2_iff]
        exact ⟨(nodeA_ok h hY (g := fun _ => true) (fun _ _ _ _ _ => rfl)).1, nodeB_ok hb hT hA hV ht⟩)
    exact key.2

theorem nodesN_ok {r k w TQ TQr dt a b e : ℕ} {κ Tq : Iv} {d : Z} (hk : E k 16 κ) (hw : E w 16 (sub (cst 1) κ)) (hT : E TQ TQr Tq) (hd : EZ a b e d) (n : ℕ) :
    ∀ {i t x y g : ℕ} {z : Z} {t' : ℤ}, nodesN r k w TQ TQr dt a b e n i t x y g = true → EZ x y g z → (t : ℤ) = t' + 1125899906842624 → nodes r κ Tq d (Int.ofNat dt) n i t' z = true := by
  induction n with
  | zero => intro i t x y g z t' _ _ _; rfl
  | succ n ih =>
    intro i t x y g z t' h hz ht
    have h' : and2 (force (chunk r i) fun c => nodeN c k w TQ TQr t x y g) (force (Nat.add i 1) fun i => force (Nat.add t dt) fun t => cmulN x y g a b e (nodesN r k w TQ TQr dt a b e n i t)) = true := h
    rw [and2_iff, force_eq, force_eq, force_eq] at h'
    obtain ⟨h1, h2⟩ := h'
    obtain ⟨x', y', g', hz', h2⟩ := cmulN_ok h2 hz hd
    have : and2 (node r i κ Tq t' z) (force (i + 1) fun i => forceI (t' + Int.ofNat dt) fun t => forceZ (cmul z d) fun z => nodes r κ Tq d (Int.ofNat dt) n i t z) = true := by
      rw [and2_iff, force_eq, forceI_eq, forceZ_eq]
      exact ⟨nodeN_ok h1 hk hw hT hz ht, ih h2 hz' (by show ((t + dt : ℕ) : ℤ) = _; push_cast; rw [ht]; show _ = t' + (dt : ℤ) + _; ring)⟩
    exact this

theorem encZ_ok {z : Z} {f : ℕ → ℕ → ℕ → Bool} (h : encZ z f = true) : ∃ x y e, EZ x y e z ∧ f x y e = true := by
  unfold encZ at h
  rcases e : Int.add z.c 2305843009213693952 with c | c
  · rcases e' : Int.add z.s 2305843009213693952 with s | s
    · rw [e, e'] at h
      change force c (fun c => force s fun s => force z.e (f c s)) = true at h
      rw [force_eq, force_eq, force_eq] at h
      have e1 : z.c + 2305843009213693952 = (c : ℤ) := e
      have e2 : z.s + 2305843009213693952 = (s : ℤ) := e'
      exact ⟨c, s, z.e, ⟨by omega, by omega, rfl⟩, h⟩
    · rw [e, e'] at h; cases h
  · rw [e] at h; cases h

theorem rowN_ok {G : Par} {r k : ℕ} {z d : Z} (h : rowN G r k z d = true) : row G r k z d = true := by
  unfold rowN at h; unfold row
  rw [forceV_eq, forceV_eq, forceV_eq, forceI_eq, and2_iff, and2_iff] at h ⊢
  obtain ⟨h1, h2, h⟩ := h
  refine ⟨h1, h2, ?_⟩
  obtain ⟨k', kr, hk, h⟩ := enc_ok h
  obtain ⟨w, wr, hw, h⟩ := enc_ok h
  obtain ⟨TQ, TQr, hT, h⟩ := enc_ok h
  obtain ⟨x, y, e, hz, h⟩ := encZ_ok h
  obtain ⟨a, b, g, hd, h⟩ := encZ_ok h
  rw [force_eq, force_eq, and2_iff, force_eq, force_eq, ble_iff] at h
  obtain ⟨h3, h⟩ := h
  rw [force_eq, forceI_eq, forceI_eq]
  refine nodesN_ok ⟨hk.m, rfl⟩ ⟨?_, rfl⟩ hT hd _ h hz ?_
  · rw [← hw.m]; rfl
  · show ((1125899906842624 - k * G.a * G.m : ℕ) : ℤ) = -((k * G.a * G.m : ℕ) : ℤ) + _
    have h3 : k * G.a * G.m ≤ 1125899906842624 := h3
    omega

theorem rowsN_ok {G : Par} {em e3 : Z} (l : List ℕ) : ∀ {k : ℕ} {z d : Z}, rowsN G em e3 l k z d = true → rows G em e3 l k z d = true := by
  induction l with
  | nil => intro k z d _; rfl
  | cons r l ih =>
    intro k z d h
    have h' : and2 (rowN G r k z d) (force (Nat.add k 1) fun k => forceZ (cmul z em) fun z => forceZ (cmul d e3) fun d => rowsN G em e3 l k z d) = true := h
    have : and2 (row G r k z d) (force (Nat.add k 1) fun k => forceZ (cmul z em) fun z => forceZ (cmul d e3) fun d => rows G em e3 l k z d) = true := by
      rw [and2_iff, force_eq, forceZ_eq, forceZ_eq] at h' ⊢
      exact ⟨rowN_ok h'.1, ih h'.2⟩
    exact this
end Tammes.FaceK

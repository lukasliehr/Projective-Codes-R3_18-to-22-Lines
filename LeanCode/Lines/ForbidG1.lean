import Lines.ForbidGK
import Lines.ForbidFC

/-! # The cheaper rows: one triangle, the triangles outside the pattern -/

noncomputable section
open Finset
namespace Lines.Forbid.G
open Tammes.CertK.Blk (Bk Sd)
open Tammes.CertK

theorem force_eq {α : Type} (x : ℕ) (f : ℕ → α) : Tammes.FaceK.force x f = f x := rfl

/-! ### The additional lane -/
/-- `S'` has one more lane with the value `A` -/
structure Lin (T U S' S A : ℕ) : Prop where
  eq : S' = S + A * T
  le : S ≤ A * U
variable {T U : ℕ}
theorem Lin.add {a b c a' b' c' : ℕ} (h : Lin T U a b c) (h' : Lin T U a' b' c') : Lin T U (a + a') (b + b') (c + c') :=
  ⟨by rw [h.eq, h'.eq]; ring, by rw [add_mul]; exact Nat.add_le_add h.le h'.le⟩
theorem Lin.mul (c : ℕ) {x : ℕ} (h : x ≤ U) : Lin T U (c * (x + T)) (c * x) c := ⟨by ring, Nat.mul_le_mul_left c h⟩
theorem Lin.top {S' S A : ℕ} (L : Lin T U S' S A) (hT : T = U * 131072) (h0 : 0 < U) (h : S' / T ≤ 65535) : S' / T = A := by
  have p : 0 < T := by omega
  have a : A ≤ S' / T := (Nat.le_div_iff_mul_le p).mpr (by rw [L.eq]; exact Nat.le_add_left _ _)
  have b : S < T := by
    refine lt_of_le_of_lt L.le (lt_of_le_of_lt (Nat.mul_le_mul_right U (a.trans h)) ?_)
    rw [hT, mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by decide) h0
  rw [L.eq, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt b, zero_add]
theorem land_top {X A J e : ℕ} (h : J < 2 ^ e) : Nat.land (X + A * 2 ^ e) J = Nat.land X J := by
  show (X + A * 2 ^ e) &&& J = X &&& J
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < e
  · have k : ((X + A * 2 ^ e) % 2 ^ e).testBit i = (X % 2 ^ e).testBit i := by rw [Nat.add_mul_mod_self_right]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, Bool.true_and] at k
    rw [k]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))), Bool.and_false, Bool.and_false]

/-- the numbers of the table are small enough -/
theorem lT_eq : lT = 2 ^ 93636 := by unfold lT; rw [shl, one_mul]
theorem lU_eq : lU = 2 ^ 93619 := by unfold lU; rw [shl, one_mul]
attribute [local irreducible] lT lU
structure SdS (U : ℕ) (k : Sd) : Prop where
  AU : k.AU ≤ U
  AL : k.AL ≤ U
  XU : k.XU ≤ U
  XL : k.XL ≤ U
  NU : k.NU ≤ U
  QU : k.QU ≤ U
structure TabS (B : Bk) : Prop where
  a : SdS lU B.a
  b : SdS lU B.b
  c : SdS lU B.c
  ins : Blk.ins 12582912 12582912 12582912 B < 2 ^ 93636
theorem tpS_ok {k : Sd} (h : tpS k = true) : SdS lU k := by
  unfold tpS at h
  simp only [Bool.and_eq_true, ble_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩
theorem tpOK_ok {B : Bk} (h : tpOK B = true) : TabS B := by
  unfold tpOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, blt_iff, lT_eq] at h
  exact ⟨tpS_ok h.1, tpS_ok h.2.1, tpS_ok h.2.2.1, h.2.2.2⟩
theorem lane : lT = lU * 131072 := by
  rw [lT_eq, lU_eq, show (131072 : ℕ) = 2 ^ 17 from rfl]; exact pow_add 2 93619 17
theorem okT_ok {B : Bk} (hB : TabS B) {m S' S A : ℕ} (L : Lin lT lU S' S A) (h : okT (blT B) m S' = true) : tR1 B m A S = true := by
  obtain ⟨h1, h⟩ := and2_iff.mp h
  have e : Nat.shiftRight S' 93636 = S' / lT := by rw [shr, lT_eq]
  have p : 0 < lU := by rw [lU_eq]; exact Nat.two_pow_pos _
  have a := L.top lane p (by rw [← e]; exact ble_iff.mp h1)
  rw [← e] at a
  rw [a] at h1 h
  obtain ⟨h2, h3⟩ := and2_iff.mp h
  refine and2_iff.mpr ⟨h1, and2_iff.mpr ⟨h2, ?_⟩⟩
  have h3 := beq_iff.mp h3
  have h3 : Nat.land (S' + (51539607551 - (m + 262144 * A)) * B.one) (Blk.ins 12582912 12582912 12582912 B) = 0 := h3
  refine beq_iff.mpr ?_
  show Nat.land (S + (51539607551 - (m + 262144 * A)) * B.one) (Blk.ins 12582912 12582912 12582912 B) = 0
  rw [L.eq, lT_eq, Nat.add_right_comm, land_top hB.ins] at h3
  exact h3

/-! ### One triangle -/
theorem uR_lin {k : Sd} (h : SdS U k) (v x : ℕ) (hT : T = lT) : Lin T U (uR v x (sdT k)) (uR v x k) (((v - 65536) + (65536 - v)) + ((x - 8192) + (8192 - x))) := by
  subst hT
  exact ((Lin.mul _ h.AU).add (Lin.mul _ h.AL)).add ((Lin.mul _ h.XU).add (Lin.mul _ h.XL))
theorem nR_lin {k : Sd} (h : SdS U k) (n q : ℕ) (hT : T = lT) : Lin T U (nR n q (sdT k)) (nR n q k) (n + q) := by subst hT; exact (Lin.mul _ h.NU).add (Lin.mul _ h.QU)
/-- the side with these numbers -/
def sG (v x n q : ℕ) : Side := ((v : ℤ) - 65536, (n : ℤ), (q : ℤ), (x : ℤ) - 8192)
theorem sG_eq (v x n q : ℕ) : sG v x n q = sN v (x + 8192) n q := by unfold sG sN; push_cast; ring_nf
theorem uR_sR (v x n q c d : ℕ) (hc : c = 65536) (hd : d = 8192) (k : Sd) : sR v (x + d) n q k = uR v x k + nR n q k := by
  have a : x + d - 16384 = x - d := by omega
  have b : 16384 - (x + d) = d - x := by omega
  have e : sR v (x + d) n q k = ((v - 65536) * k.AU + (65536 - v) * k.AL) + (((x + d - 16384) * k.XU + (16384 - (x + d)) * k.XL) + (n * k.NU + q * k.QU)) := rfl
  have f : uR v x k = ((v - 65536) * k.AU + (65536 - v) * k.AL) + ((x - 8192) * k.XU + (8192 - x) * k.XL) := rfl
  have g : nR n q k = n * k.NU + q * k.QU := rfl
  rw [e, f, g, a, b, hd]; ring
theorem aR_x (v x n q d : ℕ) (hd : d = 8192) : aR v (x + d) n q = ((v - 65536) + (65536 - v)) + ((x - 8192) + (8192 - x)) + (n + q) := by
  have e : aR v (x + d) n q = (v - 65536 + (65536 - v)) + ((x + d - 16384 + (16384 - (x + d))) + (n + q)) := rfl
  rw [e]; omega
theorem tileG {B : Bk} (hB : TabS B) {m v1 v2 v3 x1 x2 x3 n q : ℕ} (hn : n < 16384) (hq : q < 16384) (l1 : x1 < 16384) (l2 : x2 < 16384) (l3 : x3 < 16384)
    (h : okT (blT B) m (nQ (blT B) n q + (uR v1 x1 (blT B).a + (uR v2 x2 (blT B).b + uR v3 x3 (blT B).c))) = true) :
    0 < m ∧ ∀ {k : ℤ}, (m : ℤ) = k + 17179869184 → tileOK [B] (sG v1 x1 n q) (sG v2 x2 n q) (sG v3 x3 n q) k = true := by
  have N : Lin lT lU (nQ (blT B) n q) (nQ B n q) _ := (nR_lin hB.a n q rfl).add ((nR_lin hB.b n q rfl).add (nR_lin hB.c n q rfl))
  have L := N.add ((uR_lin hB.a v1 x1 rfl).add ((uR_lin hB.b v2 x2 rfl).add (uR_lin hB.c v3 x3 rfl)))
  have t := okT_ok hB L h
  have e1 : nQ B n q + (uR v1 x1 B.a + (uR v2 x2 B.b + uR v3 x3 B.c)) = sR v1 (x1 + 8192) n q B.a + (sR v2 (x2 + 8192) n q B.b + sR v3 (x3 + 8192) n q B.c) := by
    rw [uR_sR _ _ _ _ _ _ rfl rfl, uR_sR _ _ _ _ _ _ rfl rfl, uR_sR _ _ _ _ _ _ rfl rfl]
    show nR n q B.a + (nR n q B.b + nR n q B.c) + _ = _
    ring
  have e2 : n + q + (n + q + (n + q)) + (((v1 - 65536) + (65536 - v1)) + ((x1 - 8192) + (8192 - x1)) + (((v2 - 65536) + (65536 - v2)) + ((x2 - 8192) + (8192 - x2)) + (((v3 - 65536) + (65536 - v3)) + ((x3 - 8192) + (8192 - x3)))))
      = aR v1 (x1 + 8192) n q + (aR v2 (x2 + 8192) n q + aR v3 (x3 + 8192) n q) := by
    rw [aR_x _ _ _ _ _ rfl, aR_x _ _ _ _ _ rfl, aR_x _ _ _ _ _ rfl]; ring
  rw [e1, e2] at t
  have t := tR1_ok t
  refine ⟨fin_big t, fun hk => ?_⟩
  rw [sR_eq, sR_eq, sR_eq, aR_eq, aR_eq, aR_eq, ← sG_eq, ← sG_eq, ← sG_eq] at t
  have sm {v x : ℕ} (hx : x < 16384) : small (sG v x n q) = true := by rw [sG_eq]; exact small_sN (by omega) (by omega) hn hq
  exact fin_ok (sm l1) (sm l2) (sm l3) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) t hk

/-! ### The triangles outside the pattern -/
/-- the formula `tq` tests all triples that fit -/
def Tqs (tq : Tq) (ds : List Dg) : Prop := ∃ l, trOK ds l = true ∧ ∀ w p t, tq w p t = trL l fun i j k => t (w i) (w j) (w k) (p i) (p j) (p k)
theorem side_sG {z h n q w v : ℕ} (hz : z ≤ 8192) : sG (w + v + h) (8192 - z) n q = mk (((w : ℤ) - 32768) + ((v : ℤ) - 32768)) ((h : ℤ), (n : ℤ), (q : ℤ)) (-(z : ℤ)) := by
  have e1 : ((w + v + h : ℕ) : ℤ) - 65536 = ((w : ℤ) - 32768) + ((v : ℤ) - 32768) + h := by push_cast; ring
  have e2 : ((8192 - z : ℕ) : ℤ) - 8192 = -(z : ℤ) := by rw [Nat.cast_sub hz]; push_cast; ring
  unfold sG mk
  rw [e1, e2]
theorem tO_ok {B : Bk} (hB : TabS B) {ds : List Dg} {e i j k : ℕ} (hz : Nat.land e 65535 ≤ 8192)
    (h : tO (blT B) (Nat.land (Nat.shiftRight e 16) 16383) (Nat.add (nQ (blT B) (Nat.land (Nat.shiftRight e 30) 16383) (Nat.land (Nat.shiftRight e 44) 16383)) (nX (blT B) (Nat.sub 8192 (Nat.land e 65535))))
      (wO e i) (wO e j) (wO e k) (pO e i) (pO e j) (pO e k) = true) :
    tileOK [B] (side0 (polN (Nat.land (Nat.shiftRight e 16) 4398046511103)) (Nat.land e 65535 : ℕ) (coN (coG ds e i)) (coN (coG ds e j)))
      (side0 (polN (Nat.land (Nat.shiftRight e 16) 4398046511103)) (Nat.land e 65535 : ℕ) (coN (coG ds e j)) (coN (coG ds e k)))
      (side0 (polN (Nat.land (Nat.shiftRight e 16) 4398046511103)) (Nat.land e 65535 : ℕ) (coN (coG ds e k)) (coN (coG ds e i))) ((coN (coG ds e i)).P + (coN (coG ds e j)).P + (coN (coG ds e k)).P) = true := by
  have p : polN (Nat.land (Nat.shiftRight e 16) 4398046511103) = (((Nat.land (Nat.shiftRight e 16) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 30) 16383 : ℕ) : ℤ), ((Nat.land (Nat.shiftRight e 44) 16383 : ℕ) : ℤ)) := by
    unfold polN
    rw [mask42, mask14, mask14, mask14, shr, shr, shr]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> norm_num <;> omega
  have hn : Nat.land (Nat.shiftRight e 30) 16383 < 16384 := by rw [mask14]; exact Nat.mod_lt _ (by decide)
  have hq : Nat.land (Nat.shiftRight e 44) 16383 < 16384 := by rw [mask14]; exact Nat.mod_lt _ (by decide)
  rw [p]
  unfold coG coN side0
  dsimp only
  generalize Nat.land (Nat.shiftRight e 16) 16383 = c at *
  generalize Nat.land (Nat.shiftRight e 30) 16383 = n at *
  generalize Nat.land (Nat.shiftRight e 44) 16383 = q at *
  generalize Nat.land e 65535 = z at *
  generalize wO e i = a at *
  generalize wO e j = b at *
  generalize wO e k = d at *
  rw [← side_sG hz, ← side_sG hz, ← side_sG hz]
  have h : okT (blT B) (pO e i + (pO e j + pO e k) - 1632087572480) (nQ (blT B) n q + nX (blT B) (8192 - z) + (wR (a + b + c) (blT B).a + (wR (b + d + c) (blT B).b + wR (a + d + c) (blT B).c))) = true := h
  have x : nQ (blT B) n q + nX (blT B) (8192 - z) + (wR (a + b + c) (blT B).a + (wR (b + d + c) (blT B).b + wR (a + d + c) (blT B).c)) =
      nQ (blT B) n q + (uR (a + b + c) (8192 - z) (blT B).a + (uR (b + d + c) (8192 - z) (blT B).b + uR (d + a + c) (8192 - z) (blT B).c)) := by
    have u (v x : ℕ) (k : Sd) : uR v x k = wR v k + xR x k := rfl
    have w (B : Bk) (x : ℕ) : nX B x = xR x B.a + (xR x B.b + xR x B.c) := rfl
    rw [u, u, u, w, Nat.add_comm d a]; ring
  rw [x] at h
  obtain ⟨p0, t⟩ := tileG hB hn hq (by omega) (by omega) (by omega) h
  exact t (by omega)
/-- **The shared numbers of a family** -/
theorem comG_ok {B : Bk} (hB : TabS B) {I k : ℕ} {Ds : List Dg} (Fm : Fam I k Ds) {tq : Tq} (ht : Tqs tq Ds) {e : ℕ} (h : comG (blT B) tq e = true) {c : ℕ} (hc : c < k) :
    miss [B] (polN (Nat.land (Nat.shiftRight e 16) 4398046511103)) (Nat.land e 65535 : ℕ) (clsS (dsF Ds c) (Nat.shiftRight e 58)) = true := by
  unfold comG at h
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 := ble_iff.mp h1
  obtain ⟨L, k1, k2⟩ := ht
  rw [k2] at h2
  have T : Trs (trL L) Ds := ⟨L, k1, fun _ => rfl⟩
  refine miss_mono (cls_le fun e he => (Fm.dg e he).2.2 c hc) ?_
  show miss [B] _ _ (clsS (mds Ds) (Nat.shiftRight e 58)) = true
  rw [← coS_map]
  refine miss_of (d := coN ⟨0, 0, 0, 0⟩) fun i j l ij jl hl => ?_
  rw [List.length_map, coS_len] at hl
  have g (i : ℕ) (hi : i < Ds.length) : ((coS Ds (Nat.shiftRight e 58)).map coN).getD i (coN ⟨0, 0, 0, 0⟩) = coN (coG Ds e i) := by
    rw [List.getD_map, coS_get hi]; rfl
  rw [g i (by omega), g j (by omega), g l hl]
  intro ft
  exact tO_ok hB h1 (T.all h2 ij jl hl ft)
end Lines.Forbid.G
end
#print axioms Lines.Forbid.G.comG_ok

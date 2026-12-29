import Lines.ForbidH3
import Lines.ForbidRimGK
import Lines.ForbidRimK

/-! # The packed rows with rim layer: the rim sides and the missing triangles

What the loops `lpI`, `lp1`, `lp2` of `Lines/ForbidRimGK.lean` say about the list `riN` of the rim sides. -/

noncomputable section
open Finset
namespace Lines.Forbid.G.Rr
open Lines.Gen (anti distinct)
open Lines.Forbid.G.Pe (tileH uH)
open Tammes.CertK.Blk (Bk Sd)
local notation "dg" => dig 40 1099511627775

/-- a rim side: its missing dart, charge and `h`, `n` and `q`, payment -/
abbrev Ri := (ℕ × ℕ) × ℕ × ℕ × ℕ
def hdR (W : ℕ) : Ri := ((W % 64, Nat.shiftRight W 6 % 64), Nat.land (Nat.shiftRight W 12) 268435455, Nat.land (Nat.shiftRight W 40) 268435455, Nat.land (Nat.shiftRight W 68) 1099511627775)
def riN : ℕ → ℕ → List Ri
  | 0, _ => []
  | r + 1, W => hdR W :: riN r (Nat.shiftRight W 108)
def rcd (e : Ri) : ℕ := code e.1.1 e.1.2
def sZ (e : Ri) : ℕ × ℕ := (rcd e, e.2.1)
def sQ (e : Ri) : ℕ × ℕ := (rcd e, e.2.2.1)
def sP (e : Ri) : ℕ × ℕ := (rcd e, e.2.2.2)
theorem l28 (x : ℕ) : Nat.land x 268435455 < 268435456 := by rw [mask28]; exact Nat.mod_lt _ (by decide)
theorem l40 (x : ℕ) : Nat.land x 1099511627775 < 1099511627776 := by rw [mask40]; exact Nat.mod_lt _ (by decide)
theorem riN_len : ∀ r W : ℕ, (riN r W).length = r
  | 0, _ => rfl
  | r + 1, W => by show (riN r _).length + 1 = _; rw [riN_len r]
theorem riN_lt : ∀ {r W : ℕ}, ∀ e ∈ riN r W, (e.1.1 < 64 ∧ e.1.2 < 64) ∧ e.2.1 < 268435456 ∧ e.2.2.1 < 268435456 ∧ e.2.2.2 < 1099511627776
  | 0, _, _, h => absurd h List.not_mem_nil
  | r + 1, W, e, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩, l28 _, l28 _, l40 _⟩
    · exact riN_lt e h

theorem lpI_ok {K : ℕ → ℕ → ℕ → ℕ → Bool} : ∀ {r W Z Q P Y : ℕ}, lpI K r W Z Q P Y =
    K (Z + num 40 Prod.fst lnV ((riN r W).map sZ)) (Q + num 40 Prod.fst lnV ((riN r W).map sQ)) (P + num 40 Prod.fst Prod.snd ((riN r W).map sP)) (Y + ((riN r W).map fun e => e.2.2.2).sum)
  | 0, _, _, _, _, _ => rfl
  | r + 1, W, Z, Q, P, Y => by
    have h : lpI K (r + 1) W Z Q P Y = rI0 (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) W Z Q P Y (lpI K r (Nat.shiftRight W 108)) := rfl
    have e : riN (r + 1) W = hdR W :: riN r (Nat.shiftRight W 108) := rfl
    rw [h, e, mask63, mask63]
    unfold rI0 rI1
    rw [shr (W % 64) 1, shr (Nat.shiftRight W 6 % 64) 1, pow_one, cd_eq, shl, shl, shl, lpI_ok, List.map_cons, List.map_cons, List.map_cons, List.map_cons, num_cons, num_cons, num_cons, List.sum_cons]
    have t {a b c d a' b' c' d' : ℕ} (h1 : a = a') (h2 : b = b') (h3 : c = c') (h4 : d = d') : K a b c d = K a' b' c' d' := by rw [h1, h2, h3, h4]
    have v (a b : ℕ) : lnV (a, b) = 268435456 + b := rfl
    have z1 : sZ (hdR W) = (code (W % 64) (Nat.shiftRight W 6 % 64), Nat.land (Nat.shiftRight W 12) 268435455) := rfl
    have z2 : sQ (hdR W) = (code (W % 64) (Nat.shiftRight W 6 % 64), Nat.land (Nat.shiftRight W 40) 268435455) := rfl
    have z3 : sP (hdR W) = (code (W % 64) (Nat.shiftRight W 6 % 64), Nat.land (Nat.shiftRight W 68) 1099511627775) := rfl
    have z4 : (hdR W).2.2.2 = Nat.land (Nat.shiftRight W 68) 1099511627775 := rfl
    rw [z1, z2, z3, z4, v, v]
    dsimp only
    exact t (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)

/-! ### One missing triangle -/
def TileS (B : Bk) (p q r D1 D2 D3 E1 E2 E3 : ℕ) (k : ℤ) : Prop :=
  tileOK [B] (sG (p + q + D1 / 16384) (D1 % 16384) (E1 % 16384) (E1 / 16384)) (sG (q + r + D2 / 16384) (D2 % 16384) (E2 % 16384) (E2 / 16384)) (sG (r + p + D3 / 16384) (D3 % 16384) (E3 % 16384) (E3 / 16384)) k = true
theorem tl_ok {B : Bk} (hB : TabS B) {m p q r D1 D2 D3 E1 E2 E3 : ℕ} (h1 : E1 < 268435456) (h2 : E2 < 268435456) (h3 : E3 < 268435456) (h : tl (blT B) m p q r D1 D2 D3 E1 E2 E3 = true) :
    0 < m ∧ ∀ {k : ℤ}, (m : ℤ) = k + 17179869184 → TileS B p q r D1 D2 D3 E1 E2 E3 k := by
  unfold tl uH at h
  rw [shr D1 14, shr D2 14, shr D3 14, shr E1 14, shr E2 14, shr E3 14, mask14, mask14, mask14, mask14, mask14, mask14] at h
  have h : okT (blT B) m ((uR (p + q + D1 / 16384) (D1 % 16384) (blT B).a + nR (E1 % 16384) (E1 / 16384) (blT B).a) +
    ((uR (q + r + D2 / 16384) (D2 % 16384) (blT B).b + nR (E2 % 16384) (E2 / 16384) (blT B).b) + (uR (r + p + D3 / 16384) (D3 % 16384) (blT B).c + nR (E3 % 16384) (E3 / 16384) (blT B).c))) = true := h
  have md (a : ℕ) : a % 16384 < 16384 := Nat.mod_lt _ (by decide)
  exact tileH hB (md _) (by omega) (md _) (by omega) (md _) (by omega) (md _) (md _) (md _) h

/-! ### (R1) -/
def prL (cw j : ℕ) : ℕ := Nat.land (Nat.shiftRight cw (56 * j + 16)) 1099511627775
variable {B : Bk} {D0 E0 cw V R c : ℕ}
theorem prL_eq (cw j : ℕ) : prL cw j = Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775 := rfl
theorem lA_cons (B : Bk) (p q D E M : ℕ) (e : Dg) (ds : List Dg) (j : ℕ) : lA B D0 E0 cw p q D E M (e :: ds) j =
    Tammes.FaceK.and2 (tl B (Nat.sub (Nat.add M (prL cw j)) 1649267441664) p q (wV cw j) D D0 D0 E E0 E0) (lA B D0 E0 cw p q D E M ds (Nat.succ j)) := by
  have h : lA B D0 E0 cw p q D E M (e :: ds) j = Tammes.FaceK.and2 (Tammes.FaceK.force (wV cw j) fun r => Tammes.FaceK.force (Nat.sub (Nat.add M (Nat.land (Nat.shiftRight cw (Nat.add (Nat.mul 56 j) 16)) 1099511627775)) 1649267441664)
    fun m => tl B m p q r D D0 D0 E E0 E0) (lA B D0 E0 cw p q D E M ds (Nat.succ j)) := rfl
  rw [h, force_eq, force_eq, prL_eq]
theorem lA_ok (hB : TabS B) (hE0 : E0 < 268435456) {p q D E M : ℕ} (hE : E < 268435456) : ∀ {ds : List Dg} {j : ℕ}, lA (blT B) D0 E0 cw p q D E M ds j = true →
    ∀ i < ds.length, ∀ {k : ℤ}, ((M + prL cw (j + i) : ℕ) : ℤ) = k + 1666447310848 → TileS B p q (wV cw (j + i)) D D0 D0 E E0 E0 k
  | [], _, _, i, h, _, _ => absurd h (Nat.not_lt_zero i)
  | e :: ds, j, h, i, hi, k, hk => by
    rw [lA_cons] at h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases i with
    | zero =>
      obtain ⟨m0, t⟩ := tl_ok hB hE hE0 hE0 h1
      rw [Nat.add_zero] at hk ⊢
      refine t ?_
      generalize prL cw j = x at *
      have m0 : 0 < M + x - 1649267441664 := m0
      show ((M + x - 1649267441664 : ℕ) : ℤ) = _
      omega
    | succ i =>
      have s : j + 1 + i = j + (i + 1) := by omega
      have := lA_ok hB hE0 hE h2 i (Nat.lt_of_succ_lt_succ hi) (k := k) (by rw [s]; exact hk)
      rwa [s] at this
theorem lp1_ok (hB : TabS B) (hE0 : E0 < 268435456) {ds : List Dg} : ∀ {r W : ℕ}, lp1 (blT B) D0 E0 cw V R c ds r W = true → ∀ e ∈ riN r W,
    bit c (e.1.1 / 2) = true ∨ bit c (e.1.2 / 2) = true ∨ ∀ i < ds.length, ∀ {k : ℤ}, ((e.2.2.2 + (rt R (e.1.1 / 2) + rt R (e.1.2 / 2)) + prL cw i : ℕ) : ℤ) = k + 1666447310848 →
      TileS B (wt V (e.1.1 / 2)) (wt V (e.1.2 / 2)) (wV cw i) e.2.1 D0 D0 e.2.2.1 E0 E0 k
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | r + 1, W, h, e, he => by
    have h : Tammes.FaceK.and2 (l1b (blT B) D0 E0 cw V R c (Nat.land (Nat.shiftRight W 1) 31) (Nat.land (Nat.shiftRight W 7) 31) W ds) (lp1 (blT B) D0 E0 cw V R c ds r (Nat.shiftRight W 108)) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    rcases List.mem_cons.mp he with rfl | he
    · have a : Nat.land (Nat.shiftRight W 1) 31 = (hdR W).1.1 / 2 := by show _ = W % 64 / 2; rw [mask31, shr]; norm_num; omega
      have b : Nat.land (Nat.shiftRight W 7) 31 = (hdR W).1.2 / 2 := by show _ = Nat.shiftRight W 6 % 64 / 2; rw [mask31, shr, shr]; norm_num; omega
      rw [a, b] at h1
      unfold l1b at h1
      rw [brec, brec] at h1
      by_cases c1 : bit c ((hdR W).1.1 / 2) = true
      · exact .inl c1
      by_cases c2 : bit c ((hdR W).1.2 / 2) = true
      · exact .inr (.inl c2)
      rw [if_neg c1, if_neg c2] at h1
      refine .inr (.inr fun i hi k hk => ?_)
      have h1 : lA (blT B) D0 E0 cw (wt V ((hdR W).1.1 / 2)) (wt V ((hdR W).1.2 / 2)) (hdR W).2.1 (hdR W).2.2.1 ((hdR W).2.2.2 + (rt R ((hdR W).1.1 / 2) + rt R ((hdR W).1.2 / 2))) ds 0 = true := h1
      have := lA_ok hB hE0 (l28 _) h1 i hi (k := k) (by rw [Nat.zero_add]; exact hk)
      rwa [Nat.zero_add] at this
    · exact lp1_ok hB hE0 h2 e he

/-! ### (R2), (R3) -/
/-- the missing triangle `v a b` with the missing darts `e = (v → a)`, `e' = (b → v)` -/
def Two (B : Bk) (D0 E0 T Z Q P V R v a b : ℕ) (e e' : Ri) : Prop :=
  dg T (code a b) ≠ 0 ∨
  (dg Z (code a b) = 0 ∧ (dg Z (code a (anti b)) ≠ 0 ∨ ∀ {k : ℤ}, ((e.2.2.2 + e'.2.2.2 + (rt R (v / 2) + (rt R (a / 2) + rt R (b / 2))) : ℕ) : ℤ) = k + 1683627180032 →
    TileS B (wt V (v / 2)) (wt V (a / 2)) (wt V (b / 2)) e.2.1 D0 e'.2.1 e.2.2.1 E0 e'.2.2.1 k)) ∨
  (dg T (code a b) = 0 ∧ dg Z (code a b) ≠ 0 ∧ ∀ {k : ℤ}, ((e.2.2.2 + e'.2.2.2 + (rt R (v / 2) + (rt R (a / 2) + rt R (b / 2))) + dg P (code a b) : ℕ) : ℤ) = k + 1700807049216 →
    TileS B (wt V (v / 2)) (wt V (a / 2)) (wt V (b / 2)) e.2.1 (Nat.land (dg Z (code a b)) 268435455) e'.2.1 e.2.2.1 (Nat.land (dg Q (code a b)) 268435455) e'.2.2.1 k)
variable {T Z Q P : ℕ}
theorem cd_anti (a b : ℕ) : cd a (Nat.xor b 1) (a / 2) (b / 2) = code a (anti b) := by
  have : b / 2 = anti b / 2 := (anti_div b).symm
  rw [this]; exact cd_eq a (anti b)
theorem l2b_ok (hB : TabS B) (hE0 : E0 < 268435456) {v a b W W' : ℕ} (h : l2b (blT B) D0 E0 T Z Q P V R v a b W W' = true) : Two B D0 E0 T Z Q P V R v a b (hdR W) (hdR W') := by
  unfold l2b at h
  rw [shr v 1, shr a 1, shr b 1, pow_one, cd_eq, cd_anti] at h
  unfold l2c l2d at h
  rw [brec, brec, brec] at h
  by_cases c1 : dg T (code a b) = 0
  · rw [if_pos (beq_iff.mpr c1)] at h
    by_cases c2 : dg Z (code a b) = 0
    · rw [if_pos (beq_iff.mpr c2)] at h
      refine .inr (.inl ⟨c2, ?_⟩)
      by_cases c3 : dg Z (code a (anti b)) = 0
      · rw [if_pos (beq_iff.mpr c3)] at h
        right
        intro k hk
        obtain ⟨m0, t⟩ := tl_ok hB (l28 _) hE0 (l28 _) h
        refine t ?_
        have hk : ((Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775)) (Nat.add (rt R (v / 2)) (Nat.add (rt R (a / 2)) (rt R (b / 2)))) : ℕ) : ℤ) = k + 1683627180032 := hk
        generalize Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775)) (Nat.add (rt R (v / 2)) (Nat.add (rt R (a / 2)) (rt R (b / 2)))) = M at *
        have m0 : 0 < M - 1666447310848 := m0
        show ((M - 1666447310848 : ℕ) : ℤ) = _
        omega
      · exact .inl c3
    · rw [if_neg fun j => c2 (beq_iff.mp j)] at h
      refine .inr (.inr ⟨c1, c2, fun {k} hk => ?_⟩)
      obtain ⟨m0, t⟩ := tl_ok hB (l28 _) (l28 _) (l28 _) h
      refine t ?_
      have hk : ((Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775)) (Nat.add (rt R (v / 2)) (Nat.add (rt R (a / 2)) (rt R (b / 2)))) + dg P (code a b) : ℕ) : ℤ) = k + 1700807049216 := hk
      generalize Nat.add (Nat.add (Nat.land (Nat.shiftRight W 68) 1099511627775) (Nat.land (Nat.shiftRight W' 68) 1099511627775)) (Nat.add (rt R (v / 2)) (Nat.add (rt R (a / 2)) (rt R (b / 2)))) = M at *
      have m0 : 0 < M + dg P (code a b) - 1683627180032 := m0
      show ((M + dg P (code a b) - 1683627180032 : ℕ) : ℤ) = _
      omega
  · exact .inl c1
theorem l2i_ok (hB : TabS B) (hE0 : E0 < 268435456) {v a W : ℕ} : ∀ {r W' : ℕ}, l2i (blT B) D0 E0 T Z Q P V R v a W r W' = true → ∀ e ∈ riN r W',
    (e.1.2 = v → Two B D0 E0 T Z Q P V R v a e.1.1 (hdR W) e) ∧ (e.1.1 = anti v → Two B D0 E0 T Z Q P V R v a (anti e.1.2) (hdR W) e)
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | r + 1, W', h, e, he => by
    have h : Tammes.FaceK.and2 (Bool.rec (motive := fun _ => Bool) true (l2b (blT B) D0 E0 T Z Q P V R v a (Nat.land W' 63) W W') (Nat.beq (Nat.land (Nat.shiftRight W' 6) 63) v))
      (Tammes.FaceK.and2 (Bool.rec (motive := fun _ => Bool) true (l2b (blT B) D0 E0 T Z Q P V R v a (Nat.xor (Nat.land (Nat.shiftRight W' 6) 63) 1) W W') (Nat.beq (Nat.land W' 63) (Nat.xor v 1)))
        (l2i (blT B) D0 E0 T Z Q P V R v a W r (Nat.shiftRight W' 108))) = true := h
    obtain ⟨h1, h⟩ := and2_iff.mp h
    obtain ⟨h2, h3⟩ := and2_iff.mp h
    rw [mask63, mask63, brec] at h1
    rw [mask63, mask63, brec] at h2
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨fun j => ?_, fun j => ?_⟩
      · have j : Nat.beq (Nat.shiftRight W' 6 % 64) v = true := beq_iff.mpr j
        rw [if_pos j] at h1
        exact l2b_ok hB hE0 h1
      · have j : Nat.beq (W' % 64) (Nat.xor v 1) = true := beq_iff.mpr j
        rw [if_pos j] at h2
        exact l2b_ok hB hE0 h2
    · exact l2i_ok hB hE0 h3 e he
/-- the missing dart `e = (v → a)` with all missing darts that end in `v` -/
def Side2 (B : Bk) (D0 E0 T Z Q P V R c v a : ℕ) (e : Ri) (l : List Ri) : Prop :=
  v % 2 = 1 ∨ bit c (v / 2) = true ∨ ∀ e' ∈ l, (e'.1.2 = v → Two B D0 E0 T Z Q P V R v a e'.1.1 e e') ∧ (e'.1.1 = anti v → Two B D0 E0 T Z Q P V R v a (anti e'.1.2) e e')
theorem l2o_ok (hB : TabS B) (hE0 : E0 < 268435456) {v a W r W0 : ℕ} (h : l2o (blT B) D0 E0 T Z Q P V R c v a W r W0 = true) : Side2 B D0 E0 T Z Q P V R c v a (hdR W) (riN r W0) := by
  unfold l2o at h
  rw [mask1, shr v 1, pow_one, brec, brec] at h
  by_cases c1 : v % 2 = 1
  · exact .inl c1
  rw [if_neg fun j => c1 (beq_iff.mp j)] at h
  by_cases c2 : bit c (v / 2) = true
  · exact .inr (.inl c2)
  rw [if_neg c2] at h
  exact .inr (.inr (l2i_ok hB hE0 h))
theorem lp2_ok (hB : TabS B) (hE0 : E0 < 268435456) {n W0 : ℕ} : ∀ {r W : ℕ}, lp2 (blT B) D0 E0 T Z Q P V R c n W0 r W = true → ∀ e ∈ riN r W,
    Side2 B D0 E0 T Z Q P V R c e.1.1 e.1.2 e (riN n W0) ∧ Side2 B D0 E0 T Z Q P V R c (anti e.1.2) (anti e.1.1) e (riN n W0)
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | r + 1, W, h, e, he => by
    have h : Tammes.FaceK.and2 (Tammes.FaceK.and2 (l2o (blT B) D0 E0 T Z Q P V R c (Nat.land W 63) (Nat.land (Nat.shiftRight W 6) 63) W n W0)
      (l2o (blT B) D0 E0 T Z Q P V R c (Nat.xor (Nat.land (Nat.shiftRight W 6) 63) 1) (Nat.xor (Nat.land W 63) 1) W n W0)) (lp2 (blT B) D0 E0 T Z Q P V R c n W0 r (Nat.shiftRight W 108)) = true := h
    obtain ⟨h1, h3⟩ := and2_iff.mp h
    obtain ⟨h1, h2⟩ := and2_iff.mp h1
    rw [mask63, mask63] at h1 h2
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨l2o_ok hB hE0 h1, l2o_ok hB hE0 h2⟩
    · exact lp2_ok hB hE0 h3 e he
end Lines.Forbid.G.Rr
end
#print axioms Lines.Forbid.G.Rr.lpI_ok
#print axioms Lines.Forbid.G.Rr.lp1_ok
#print axioms Lines.Forbid.G.Rr.lp2_ok

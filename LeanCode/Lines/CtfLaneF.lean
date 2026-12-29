import Lines.CtfChkF
import Lines.CertPairS
import Tammes.CertBlkTab

/-! # Blocks of products of levels and places: what the kernel check says

`bkK_sound`: an accepted block has the values of the table in its lanes, in the form `SdOk` of `Tammes/CertBlk.lean`, with the nodes `Nd`. `msk_bit`, `fuK_bit`: the bits of the masks. -/

noncomputable section
namespace Lines.Ctf
open Tammes Tammes.CertK Tammes.CertK.Row
open Tammes.FaceK (force and2 nd)
open Tammes.CertK.Blk (Sd Bk SdOk ofB ofB_cons on on_eq rd rd_lt mg)
open Lines.Pair (lan_app lan_lt)

/-! ### Lanes in lanes -/
theorem pw_eq (b : ℕ) (f : ℕ → ℕ) : ∀ n, pw b f n = lan b n f
  | 0 => rfl
  | n + 1 => by
    show pw b f n + (f n) <<< (b * n) = _
    rw [pw_eq b f n, lan_app n 1, Nat.shiftLeft_eq]
    show _ = _ + 2 ^ (b * n) * (f (n + 0) + 2 ^ b * 0)
    rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, mul_comm (f n)]
theorem lan_nest (b : ℕ) {n : ℕ} (hn : 0 < n) : ∀ (k : ℕ) (f : ℕ → ℕ → ℕ), lan (b * n) k (fun x => lan b n (f x)) = lan b (k * n) fun t => f (t / n) (t % n)
  | 0, f => by rw [Nat.zero_mul]; rfl
  | k + 1, f => by
    rw [show (k + 1) * n = n + k * n by ring, lan_app (b := b) n (k * n)]
    show lan b n (f 0) + 2 ^ (b * n) * lan (b * n) k (fun x => lan b n (f (x + 1))) = _
    rw [lan_nest b hn k fun x => f (x + 1)]
    congr 1
    · exact lan_congr fun i hi => by rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · congr 1; exact lan_congr fun i _ => by rw [Nat.add_div_left _ hn, Nat.add_mod_left]
/-- a window of a number -/
theorem lan_window {b : ℕ} {g : ℕ → ℕ} {n y r : ℕ} (hg : ∀ i < n, g i < 2 ^ b) (h : y + r ≤ n) : ((lan b n g) >>> (b * y)) % 2 ^ (b * r) = lan b r fun z => g (y + z) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show y + r + c = y + (r + c) by ring, lan_app, lan_app, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (lan_lt fun i hi => hg i (by omega)), Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lan_lt fun i hi => hg _ (by omega))]
theorem ofB_range : ∀ (n : ℕ) (f : ℕ → ℕ), ofB ((List.range n).map f) = lan 36 n f
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.range_succ_eq_map, List.map_cons, ofB_cons, List.map_map]
    show _ = f 0 + 2 ^ 36 * _
    rw [show (f ∘ Nat.succ) = fun i => f (i + 1) from rfl, ofB_range n]; norm_num

/-! ### The nodes of a block -/
/-- node of the lane `t` -/
def nodeB (k i j p r t : ℕ) : ℕ × ℕ × ℕ := (k + t / ((p + 1) * (r + 1)), i + t % ((p + 1) * (r + 1)) / (r + 1), j + t % ((p + 1) * (r + 1)) % (r + 1))
def Nd (k i j q p r : ℕ) : List (ℕ × ℕ × ℕ) := (List.range (lanes q p r)).map (nodeB k i j p r)
theorem Nd_len (k i j q p r : ℕ) : (Nd k i j q p r).length = (q + 1) * ((p + 1) * (r + 1)) := by unfold Nd; rw [List.length_map, List.length_range]; rfl
/-- the lane of the node `(k + x, i + y, j + z)` -/
def lnB (p r x y z : ℕ) : ℕ := x * ((p + 1) * (r + 1)) + (y * (r + 1) + z)
section
variable {q p r x y z : ℕ}
theorem lnB_lt (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) : lnB p r x y z < (q + 1) * ((p + 1) * (r + 1)) ∧ y * (r + 1) + z < (p + 1) * (r + 1) := by
  have a : y * (r + 1) + z < (p + 1) * (r + 1) := by nlinarith
  refine ⟨?_, a⟩
  unfold lnB
  have : (x + 1) * ((p + 1) * (r + 1)) ≤ (q + 1) * ((p + 1) * (r + 1)) := Nat.mul_le_mul_right _ (by omega)
  nlinarith
theorem lnB_div (hy : y ≤ p) (hz : z ≤ r) : lnB p r x y z / ((p + 1) * (r + 1)) = x ∧ lnB p r x y z % ((p + 1) * (r + 1)) / (r + 1) = y ∧ lnB p r x y z % ((p + 1) * (r + 1)) % (r + 1) = z := by
  have a := (lnB_lt (q := x) le_rfl hy hz).2
  unfold lnB
  have e1 : (x * ((p + 1) * (r + 1)) + (y * (r + 1) + z)) / ((p + 1) * (r + 1)) = x := by
    rw [mul_comm x, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt a, Nat.add_zero]
  have e2 : (x * ((p + 1) * (r + 1)) + (y * (r + 1) + z)) % ((p + 1) * (r + 1)) = y * (r + 1) + z := by
    rw [mul_comm x, Nat.mul_add_mod, Nat.mod_eq_of_lt a]
  rw [e1, e2]
  refine ⟨rfl, ?_, ?_⟩
  · rw [mul_comm y, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · rw [mul_comm y, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
theorem Nd_get {k i j : ℕ} (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) : ∃ h : lnB p r x y z < (Nd k i j q p r).length, (Nd k i j q p r)[lnB p r x y z] = (k + x, i + y, j + z) := by
  refine ⟨by rw [Nd_len]; exact (lnB_lt hx hy hz).1, ?_⟩
  unfold Nd nodeB
  rw [List.getElem_map, List.getElem_range]
  obtain ⟨a, b, c⟩ := lnB_div (x := x) hy hz
  rw [a, b, c]
theorem Nd_mem {k i j : ℕ} {t : ℕ × ℕ × ℕ} (h : t ∈ Nd k i j q p r) : (k ≤ t.1 ∧ t.1 ≤ k + q) ∧ (i ≤ t.2.1 ∧ t.2.1 ≤ i + p) ∧ (j ≤ t.2.2 ∧ t.2.2 ≤ j + r) := by
  unfold Nd at h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  have hs : s < (q + 1) * ((p + 1) * (r + 1)) := List.mem_range.mp hs
  have a : s / ((p + 1) * (r + 1)) < q + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have b : s % ((p + 1) * (r + 1)) / (r + 1) < p + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.mod_lt _ (by positivity))
  have c : s % ((p + 1) * (r + 1)) % (r + 1) < r + 1 := Nat.mod_lt _ (by omega)
  unfold nodeB
  exact ⟨⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ a) _⟩, ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ b) _⟩, Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ c) _⟩
end
/-- three nested sums are one number with the lanes of `Nd` -/
theorem nest3 (k i j q p r : ℕ) (w : ℕ × ℕ × ℕ → ℕ) :
    lan (36 * ((p + 1) * (r + 1))) (q + 1) (fun x => lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z => w (k + x, i + y, j + z)) = ofB ((Nd k i j q p r).map w) := by
  have e : (fun x => lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z => w (k + x, i + y, j + z)) =
      fun x => lan 36 ((p + 1) * (r + 1)) fun s => w (k + x, i + s / (r + 1), j + s % (r + 1)) := by
    funext x; rw [lan_nest 36 (by omega) (p + 1) fun y z => w (k + x, i + y, j + z)]
  rw [e, lan_nest 36 (by positivity) (q + 1) fun x s => w (k + x, i + s / (r + 1), j + s % (r + 1))]
  unfold Nd; rw [List.map_map, ofB_range]; rfl

/-! ### One level -/
theorem ones_lan (n : ℕ) : pw 36 (fun _ => 1) n = lan 36 n fun _ => 1 := pw_eq _ _ _
theorem lvA_eq (p r i : ℕ) (g : ℕ → ℕ) : lvA p r i g = lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun _ => g (i + y) := by
  unfold lvA
  rw [pw_eq]
  refine lan_congr fun y _ => ?_
  show g (i + y) * pw 36 (fun _ => 1) (r + 1) = _
  rw [pw_eq, lan_mul]; simp only [mul_one]
theorem lvB_eq (p r j : ℕ) (g : ℕ → ℕ) : lvB p r j g = lan (36 * (r + 1)) (p + 1) fun _ => lan 36 (r + 1) fun z => g (j + z) := by
  show pw 36 (fun z => g (j + z)) (r + 1) * pw (36 * (r + 1)) (fun _ => 1) (p + 1) = _
  rw [pw_eq, pw_eq, lan_mul]; simp only [mul_one]
theorem lvC_eq (p r c : ℕ) {g : ℕ → ℕ} (hg : ∀ i ≤ c, g i < 2 ^ 36) : lvC p r c g = lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z => g (c - (y + z)) := by
  unfold lvC
  rw [fast_force, pw_eq, pw_eq]
  refine lan_congr fun y hy => ?_
  exact lan_window (b := 36) (g := fun s => g (c - s)) (n := p + r + 1) (r := r + 1) (fun i _ => hg _ (by omega)) (by omega)
theorem lvK_eq (k q w : ℕ) (lv : (ℕ → ℕ) → ℕ) (l : List ℕ) (h : ℕ → ℕ → ℕ) : lvK k q w lv l h = lan (36 * w) (q + 1) fun x => lv (h (l.getD (k + x) 0)) := by
  unfold lvK
  rw [pw_eq]
  exact lan_congr fun x _ => by rw [fast_force]; rfl

variable {m k i j q p r : ℕ} {l d : List ℕ}
theorem sdK_sound (sl : Small (m + 1) l) (hd : d.length = l.length) (hk : k + q < l.length) {lv : (ℕ → ℕ) → ℕ} {pl : ℕ × ℕ × ℕ → ℕ}
    (hl : ∀ (x : ℕ) (g : ℕ → ℕ), (∀ i ≤ m, g i < 2 ^ 36) → lv g = lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z => g (pl (k + x, i + y, j + z))) {T : Sd}
    (h : sdK k q ((p + 1) * (r + 1)) lv l d T = true) : SdOk l d (Nd k i j q p r) pl T := by
  unfold sdK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have G {R : List ℕ} (hR : R.length = l.length) {F : ℕ → ℕ → ℕ} (hF : ∀ r ∈ R, ∀ i ≤ m, F r i < 2 ^ 36) {t : ℕ} (h : Nat.beq t (lvK k q ((p + 1) * (r + 1)) lv R F) = true) :
      t = ofB ((Nd k i j q p r).map fun x => F (R.getD x.1 0) (pl x)) := by
    rw [Nat.eq_of_beq_eq_true h, lvK_eq, ← nest3]
    exact lan_congr fun x hx => hl x _ (hF _ (mg (by omega)))
  have U {c : ℕ} (hc : c < 8) : ∀ r ∈ l, ∀ i ≤ m, up c r i < 2 ^ 36 := fun r hr i hi => lt_of_le_of_lt (up_eq sl hr (by omega) hc).2 (by norm_num)
  have W {c : ℕ} (hc : c < 8) : ∀ r ∈ l, ∀ i ≤ m, lw c r i < 2 ^ 36 := fun r hr i hi => lt_of_le_of_lt (lw_eq sl hr (by omega) hc).2 (by norm_num)
  rw [show upN = up from upN_eq] at h0 h2 h4 h5
  rw [show lwN = lw from lwN_eq] at h1 h3 h6
  exact ⟨G rfl (U (by norm_num)) h0, G rfl (W (by norm_num)) h1, G rfl (U (by norm_num)) h2, G rfl (W (by norm_num)) h3, G rfl (U (by norm_num)) h4, G rfl (U (by norm_num)) h5,
    G rfl (W (by norm_num)) h6, G hd (fun r _ i _ => rd_lt r i) h7⟩

/-! ### Masks -/
theorem lan3_bit {w : ℕ → ℕ → ℕ → ℕ} (hw : ∀ x y z, w x y z < 2 ^ 36) {x y z c : ℕ} (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) (hc : c < 36) :
    (lan (36 * ((p + 1) * (r + 1))) (q + 1) (fun x => lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) (w x y))).testBit (36 * lnB p r x y z + c) = (w x y z).testBit c := by
  have b1 : ∀ x y, lan 36 (r + 1) (w x y) < 2 ^ (36 * (r + 1)) := fun x y => lan_lt fun z _ => hw x y z
  have b2 : ∀ x, lan (36 * (r + 1)) (p + 1) (fun y => lan 36 (r + 1) (w x y)) < 2 ^ (36 * ((p + 1) * (r + 1))) := fun x => by
    have := lan_lt (b := 36 * (r + 1)) (n := p + 1) (f := fun y => lan 36 (r + 1) (w x y)) fun y _ => b1 x y
    rwa [show 36 * (r + 1) * (p + 1) = 36 * ((p + 1) * (r + 1)) by ring] at this
  have s := (lnB_lt (q := q) hx hy hz).2
  rw [show 36 * lnB p r x y z + c = 36 * ((p + 1) * (r + 1)) * x + (36 * (y * (r + 1) + z) + c) by unfold lnB; ring, lan_bit (fun x _ => b2 x) (by omega) (by omega),
    show 36 * (y * (r + 1) + z) + c = 36 * (r + 1) * y + (36 * z + c) by ring, lan_bit (fun y _ => b1 x y) (by omega) (by omega), lan_bit (fun z _ => hw x y z) (by omega) hc]
theorem ite3_eq (lo hi x v : ℕ) : ite3 lo hi x v = if lo ≤ x ∧ x ≤ hi then v else 0 := by
  have : ite3 lo hi x v = if and2 (Nat.ble lo x) (Nat.ble x hi) = true then v else 0 := by unfold ite3; cases and2 (Nat.ble lo x) (Nat.ble x hi) <;> rfl
  rw [this]; simp only [and2_iff, Nat.ble_eq]
theorem msk_bit {k0 k1 i0 i1 j0 j1 x y z : ℕ} (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) (ax : k0 ≤ x ∧ x ≤ k1) (ay : i0 ≤ y ∧ y ≤ i1) (az : j0 ≤ z ∧ z ≤ j1) :
    (msk q p r k0 k1 i0 i1 j0 j1).testBit (36 * lnB p r x y z + 35) = true := by
  have z0 (b n : ℕ) : lan b n (fun _ => 0) = 0 := by have := lan_mul (b := b) 0 n fun _ => 0; rw [Nat.zero_mul] at this; simpa using this.symm
  have e : msk q p r k0 k1 i0 i1 j0 j1 = lan (36 * ((p + 1) * (r + 1))) (q + 1) (fun x => lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z =>
      if (k0 ≤ x ∧ x ≤ k1) ∧ (i0 ≤ y ∧ y ≤ i1) ∧ j0 ≤ z ∧ z ≤ j1 then 34359738368 else 0) := by
    unfold msk
    simp only [fast_force, pw_eq, ite3_eq]
    refine lan_congr fun x _ => ?_
    by_cases a : k0 ≤ x ∧ x ≤ k1
    · rw [if_pos a]
      refine lan_congr fun y _ => ?_
      by_cases b : i0 ≤ y ∧ y ≤ i1
      · rw [if_pos b]; exact lan_congr fun z _ => by simp only [a, b, true_and]
      · rw [if_neg b]; simp only [b, false_and, and_false, if_false, z0]
    · rw [if_neg a]; simp only [a, false_and, if_false, z0]
  rw [e, lan3_bit (fun x y z => by split_ifs <;> norm_num) hx hy hz (by norm_num), if_pos ⟨ax, ay, az⟩]; decide
theorem fuK_bit {c x y z : ℕ} (hx : x ≤ q) (hy : y ≤ p) (hz : z ≤ r) (h : y + z ≤ c) : (fuK q p r c).testBit (36 * lnB p r x y z + 35) = true := by
  have e : fuK q p r c = lan (36 * ((p + 1) * (r + 1))) (q + 1) (fun _ => lan (36 * (r + 1)) (p + 1) fun y => lan 36 (r + 1) fun z => if y + z ≤ c then 34359738368 else 0) := by
    unfold fuK
    simp only [pw_eq]
    refine lan_congr fun x _ => lan_congr fun y _ => lan_congr fun z _ => ?_
    have : ∀ b : Bool, (Bool.rec 0 34359738368 b : ℕ) = if b = true then 34359738368 else 0 := fun b => by cases b <;> rfl
    rw [this]; simp only [Nat.ble_eq]; rfl
  rw [e, lan3_bit (fun x y z => by split_ifs <;> norm_num) hx hy hz (by norm_num), if_pos h]; decide

/-! ### A block -/
/-- what is known about a block; `m`: number of parts of the table -/
structure BkR (m : ℕ) (l d : List ℕ) (k i j q p r : ℕ) (B : Bk) : Prop where
  a : SdOk l d (Nd k i j q p r) (fun x => x.2.1) B.a
  b : SdOk l d (Nd k i j q p r) (fun x => x.2.2) B.b
  c : SdOk l d (Nd k i j q p r) (fun x => m - x.2.1 - x.2.2) B.c
  one : B.one = ofB ((Nd k i j q p r).map fun _ => 1)
  hi : B.hi = 34359738368 * B.one
  fu : ∀ x ≤ q, ∀ y ≤ p, ∀ z ≤ r, i + y + (j + z) ≤ m → B.fu.testBit (36 * lnB p r x y z + 35) = true
theorem bkK_sound (sl : Small (m + 1) l) (hd : d.length = l.length) (hk : k + q < l.length) (hi : i + p ≤ m) {B : Bk}
    (h : bkK m l d k i j q p r B = true) : BkR m l d k i j q p r B := by
  obtain ⟨a, b, c, o, hh, u⟩ := B
  unfold bkK oneK at h
  simp only [and2_iff, fast_force] at h
  obtain ⟨h0, h1, h2, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨sdK_sound (i := i) (j := j) (p := p) (r := r) sl hd hk (fun x g _ => lvA_eq p r i g) h0, sdK_sound (i := i) (j := j) (p := p) (r := r) sl hd hk (fun x g _ => lvB_eq p r j g) h1,
    sdK_sound (i := i) (j := j) (p := p) (r := r) sl hd hk (fun x g hg => ?_) h2, ?_, Nat.eq_of_beq_eq_true h4, fun x hx y hy z hz e => ?_⟩
  · refine (lvC_eq p r (m - (i + j)) fun s hs => hg s (by omega)).trans (lan_congr fun y _ => lan_congr fun z _ => ?_)
    show g (m - (i + j) - (y + z)) = g (m - (i + y) - (j + z))
    congr 1; omega
  · show o = _
    rw [Nat.eq_of_beq_eq_true h3, on_eq, Nd_len]; rfl
  · show u.testBit _ = true
    rw [Nat.eq_of_beq_eq_true h5]
    refine fuK_bit hx hy hz ?_
    show y + z ≤ min (m - (i + j)) (p + r)
    omega
end Lines.Ctf
#print axioms Lines.Ctf.bkK_sound

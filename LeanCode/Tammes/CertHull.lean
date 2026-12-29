import Tammes.CertHullK
import Tammes.CertSound
import Tammes.GenList

/-! # Certificates for the list of the search

The maps of the search are bytes in one number `HH` (`Gen.mapOf`). `allH_sound`: accepted certificates exclude these maps. -/

noncomputable section
namespace Tammes.CertK
open Gen

theorem digits {a b c : ℕ} (a1 : a < 32) (b1 : b < 32) (c1 : c < 32) (X : ℕ) : (a + (32 * b + 1024 * c) + 32768 * X) % 32 = a ∧
    (a + (32 * b + 1024 * c) + 32768 * X) >>> 5 % 32 = b ∧ (a + (32 * b + 1024 * c) + 32768 * X) >>> 10 % 32 = c ∧ (a + (32 * b + 1024 * c) + 32768 * X) >>> 15 = X := by
  simp only [Nat.shiftRight_eq_div_pow]
  have h1 : (a + (32 * b + 1024 * c) + 32768 * X) / 2 ^ 5 = b + 32 * c + 1024 * X := by omega
  have h2 : (a + (32 * b + 1024 * c) + 32768 * X) / 2 ^ 10 = c + 32 * X := by omega
  have h3 : (a + (32 * b + 1024 * c) + 32768 * X) / 2 ^ 15 = X := by omega
  rw [h1, h2, h3]
  omega

theorem byt_div (w i j : ℕ) : byt (w / 256 ^ i) j = byt w (i + j) := by unfold byt; rw [Nat.div_div_eq_div_mul, pow_add]

theorem lab_eq (F k s : ℕ) (hs : s = 8 * k + 3) : (F >>> s) % 32 = byt F k / 8 := by
  rw [Nat.shiftRight_eq_div_pow, hs, pow_add, ← Nat.div_div_eq_div_mul, pow8, byt]; omega

theorem dec_conv (n F : ℕ) : dec (n + 1) (conv (n + 1) F) =
    (byt F 0 / 8 - 1, byt F 1 / 8 - 1, byt F 2 / 8 - 1) :: dec n (conv n (F / 256 ^ 3)) := by
  have e : conv (n + 1) F = ((F >>> 3) % 32 - 1 + (32 * ((F >>> 11) % 32 - 1) + 1024 * ((F >>> 19) % 32 - 1))) + 32768 * conv n (F >>> 24) := rfl
  have d : ∀ G, dec (n + 1) G = (G % 32, (G >>> 5) % 32, (G >>> 10) % 32) :: dec n (G >>> 15) := fun _ => rfl
  have x4 : F >>> 24 = F / 256 ^ 3 := by rw [Nat.shiftRight_eq_div_pow]; norm_num
  have l : ∀ k, byt F k / 8 - 1 < 32 := fun k => by have := byt_lt F k; omega
  obtain ⟨d1, d2, d3, d4⟩ := digits (l 0) (l 1) (l 2) (conv n (F / 256 ^ 3))
  rw [d, e, x4, lab_eq F 0 3 rfl, lab_eq F 1 11 rfl, lab_eq F 2 19 rfl, d1, d2, d3, d4]

/-- the code of a map has the same triples -/
theorem triples_conv {nv : ℕ} [NeZero nv] (F : ℕ) : triples nv (conv (fc nv) F) = mapOf nv F := by
  have key : ∀ n F, (dec n (conv n F)).map (fun t => (fin nv t.1, fin nv t.2.1, fin nv t.2.2)) = (List.range n).map (triOf nv F) := by
    intro n
    induction n with
    | zero => intro F; rfl
    | succ n ih =>
      intro F
      rw [dec_conv, List.map_cons, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ rfl (List.map_congr_left fun i _ => ?_)
      show triOf nv (F / 256 ^ 3) i = triOf nv F (i + 1)
      unfold triOf
      simp only [byt_div]
      rw [show 3 + 3 * i = 3 * (i + 1) by ring, show 3 + (3 * i + 1) = 3 * (i + 1) + 1 by ring, show 3 + (3 * i + 2) = 3 * (i + 1) + 2 by ring]
  exact key (fc nv) F

/-- **Accepted certificates exclude maps of the list.** -/
theorem allH_sound {c0 : ℝ} (h1 : c0 < 1) {n : ℕ} {l : List ℕ} {Tb : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tb) {nv : ℕ} [NeZero nv] {HH : ℕ}
    {L : List (ℕ × ℕ)} (hc : allH Tb nv HH L = true) : ∀ p ∈ L, SOut c0 (mapOf nv (hullAt (24 * fc nv) HH p.1)) := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons a L ih =>
    have hc' : FaceK.and2 (one Tb nv (hcode nv HH a.1) a.2) (allH Tb nv HH L) = true := hc
    obtain ⟨c1, c2⟩ := and2_iff.mp hc'
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [← triples_conv]; exact one_sound h1 g h t c1
    · exact ih c2 p hp

theorem mem_pairs {k i : ℕ} {l : List ℕ} (hi : i < l.length) : ∃ C, (k + i, C) ∈ pairs k l := by
  induction l generalizing k i with
  | nil => simp at hi
  | cons a l ih =>
    have e : pairs k (a :: l) = (k, a) :: pairs (k + 1) l := rfl
    rw [e]
    cases i with
    | zero => exact ⟨a, by simp⟩
    | succ i =>
      obtain ⟨C, h⟩ := ih (k := k + 1) (i := i) (by simpa using hi)
      exact ⟨C, List.mem_cons_of_mem _ (by rwa [show k + (i + 1) = k + 1 + i by ring])⟩

/-- a block of maps with consecutive numbers -/
theorem block_sound {c0 : ℝ} (h1 : c0 < 1) {n : ℕ} {l : List ℕ} {Tb : Tb} (g : Grid c0 n l) (h : Small n l) (t : TbOk n l Tb) {nv : ℕ} [NeZero nv] {HH k len : ℕ}
    {L : List ℕ} (hl : L.length = len) (hc : allH Tb nv HH (pairs k L) = true) : ∀ j, k ≤ j → j < k + len → SOut c0 (mapOf nv (hullAt (24 * fc nv) HH j)) := by
  intro j h2 h3
  obtain ⟨C, m⟩ := mem_pairs (k := k) (i := j - k) (l := L) (by omega)
  rw [Nat.add_sub_cancel' h2] at m
  exact allH_sound h1 g h t hc _ m

end Tammes.CertK

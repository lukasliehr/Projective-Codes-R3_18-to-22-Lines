import Tammes.CertBlk
import Tammes.CertBlkTabK

/-! # Soundness of the check of the tables in blocks: `good_of` -/

noncomputable section
namespace Tammes.CertK.Blk
open FaceK (force and2 nd)

theorem ofB_append (l r : List ℕ) : ofB (l ++ r) = ofB l + ofB r <<< (36 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.cons_append, ofB_cons, ih, List.length_cons, Nat.shiftLeft_eq, pow_mul, pow_succ]; norm_num; ring
theorem ofB_lt {l : List ℕ} (h : ∀ a ∈ l, a < 68719476736) : ofB l < 2 ^ (36 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have := h a (List.mem_cons_self ..)
    rw [ofB_cons, List.length_cons, show 36 * (l.length + 1) = 36 * l.length + 36 by ring, pow_add]; norm_num; omega
theorem ofB_split {l : List ℕ} (h : ∀ a ∈ l, a < 68719476736) (k : ℕ) (hk : k ≤ l.length) :
    ofB l &&& (2 ^ (36 * k) - 1) = ofB (l.take k) ∧ ofB l >>> (36 * k) = ofB (l.drop k) := by
  have e : ofB l = ofB (l.take k) + 2 ^ (36 * k) * ofB (l.drop k) := by
    conv_lhs => rw [← List.take_append_drop k l, ofB_append]
    rw [List.length_take, min_eq_left hk, Nat.shiftLeft_eq, mul_comm]
  have b : ofB (l.take k) < 2 ^ (36 * k) := by
    have := ofB_lt (l := l.take k) fun a ha => h a (List.mem_of_mem_take ha)
    rwa [List.length_take, min_eq_left hk] at this
  constructor
  · rw [Nat.and_two_pow_sub_one_eq_mod, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b]
  · rw [Nat.shiftRight_eq_div_pow, e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt b, zero_add]
theorem ones_eq {ι : Type} (l : List ι) : ofB (l.map fun _ => 1) * 68719476735 + 1 = 2 ^ (36 * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have p : (2 : ℕ) ^ (36 * (l.length + 1)) = 2 ^ (36 * l.length) * 68719476736 := by rw [show 36 * (l.length + 1) = 36 * l.length + 36 by ring, pow_add]; norm_num
    rw [List.map_cons, ofB_cons, List.length_cons, p, ← ih]; ring
theorem on_eq {ι : Type} (l : List ι) : ofB (l.map fun _ => 1) = on l.length := by
  have e : ∀ k, on k = (2 ^ (36 * k) - 1) / 68719476735 := fun k => rfl
  rw [e, ← ones_eq l, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by norm_num)]

/-- the pieces one after the other -/
theorem tree_eq {n : ℕ} {cn : ℕ → ℕ → ℕ} {f : ℕ → ℕ} {v : ℕ → List ℕ} (hc : ∀ a c, a + c ≤ n → ((List.range' a c).flatMap v).length = cn a c) (hf : ∀ i < n, f i = ofB (v i)) :
    ∀ d a, a < n → tree n cn f d a = ofB ((List.range' a (min (2 ^ d) (n - a))).flatMap v)
  | 0, a, ha => by
    rw [show min (2 ^ 0) (n - a) = 1 by rw [pow_zero]; omega]
    simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hf a ha
  | d + 1, a, ha => by
    have e : tree n cn f (d + 1) a = Bool.rec (motive := fun _ => ℕ) (tree n cn f d a) (tree n cn f d a + (tree n cn f d (a + 2 ^ d)) <<< (36 * cn a (2 ^ d))) (Nat.blt (a + 2 ^ d) n) := by
      show force _ _ = _
      rw [fast_force]; rfl
    rw [e]
    have p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases c : Nat.blt (a + 2 ^ d) n with
    | false =>
      have c : ¬ a + 2 ^ d < n := fun h => by
        have : Nat.blt (a + 2 ^ d) n = true := Nat.ble_eq_true_of_le h
        rw [c] at this; exact absurd this (by decide)
      show tree n cn f d a = _
      rw [tree_eq hc hf d a ha, show min (2 ^ (d + 1)) (n - a) = min (2 ^ d) (n - a) by omega]
    | true =>
      have c : a + 2 ^ d < n := Nat.le_of_ble_eq_true c
      show tree n cn f d a + (tree n cn f d (a + 2 ^ d)) <<< (36 * cn a (2 ^ d)) = _
      rw [tree_eq hc hf d a ha, tree_eq hc hf d _ c, show min (2 ^ d) (n - a) = 2 ^ d by omega, show min (2 ^ (d + 1)) (n - a) = 2 ^ d + min (2 ^ d) (n - (a + 2 ^ d)) by omega,
        ← hc a (2 ^ d) c.le, ← ofB_append, ← List.flatMap_append, List.range'_append_1]

variable {n e : ℕ}
theorem row_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) : row n e g = ofB ((List.range n).map g) := by
  unfold row
  rw [tree_eq (v := fun i => [g i]) (fun a c _ => by simp) (fun i _ => by simp) e 0 n0, show min (2 ^ e) (n - 0) = n by omega, List.range_eq_range']
  generalize List.range' 0 n = l
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl
theorem cT_eq {f : ℕ → List ℕ} (hf : ∀ i, (f i).length = n - i) (a c : ℕ) (h : a + c ≤ n) : ((List.range' a c).flatMap f).length = cT n a c := by
  have key : ∀ c, a + c ≤ n → 2 * ((List.range' a c).flatMap f).length + c * (c - 1) = 2 * (c * (n - a)) := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro h
      have ih := ih (by omega)
      rw [← List.range'_append_1 (s := a) (m := c) (n := 1), List.flatMap_append, List.length_append]
      simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, hf]
      obtain ⟨x, rfl⟩ : ∃ x, n = a + c + 1 + x := ⟨n - (a + c + 1), by omega⟩
      rw [show a + c + 1 + x - a = c + 1 + x by omega] at ih ⊢
      rw [show a + c + 1 + x - (a + c) = 1 + x by omega]
      cases c with
      | zero => simp at ih ⊢
      | succ c => simp only [Nat.add_sub_cancel] at ih ⊢; nlinarith
  have := key c h
  show _ = c * (n - a) - c * (c - 1) / 2
  omega
theorem lv0_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) : lv0 n e g = ofB ((idx n).map fun p => g p.1) := by
  rw [idx_map]
  unfold lv0
  rw [tree_eq (v := fun i => (List.range (n - i)).map fun _ => g i) (cT_eq fun i => by simp) (fun i _ => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  show g i * on (n - i) = _
  have := on_eq (List.range (n - i))
  rw [List.length_range] at this
  rw [← this, ofB_mul]; simp only [mul_one]
theorem lv1_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 68719476736) : lv1 n e g = ofB ((idx n).map fun p => g p.2) := by
  rw [idx_map]
  unfold lv1
  rw [fast_force, row_eq n0 ne, tree_eq (v := fun i => (List.range (n - i)).map fun j => g j) (cT_eq fun i => by simp) (fun i _ => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  have := (ofB_split (l := (List.range n).map g) (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hg i (List.mem_range.mp hi)) (n - i) (by simp)).1
  refine this.trans ?_
  rw [← List.map_take, List.take_range, min_eq_left (by omega)]
theorem lv2_eq (n0 : 0 < n) (ne : n ≤ 2 ^ e) (g : ℕ → ℕ) (hg : ∀ i < n, g i < 68719476736) : lv2 n e g = ofB ((idx n).map fun p => g (n - 1 - p.1 - p.2)) := by
  rw [idx_map]
  unfold lv2
  simp only [fast_force]
  rw [row_eq n0 ne, tree_eq (v := fun i => (List.range (n - i)).map fun j => g (n - 1 - i - j)) (cT_eq fun i => by simp) (fun i hi => ?_) e 0 n0, show min (2 ^ e) (n - 0) = n by omega]
  have := (ofB_split (l := (List.range n).map fun i => g (n - 1 - i)) (fun a ha => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; exact hg _ (by omega)) i (by simp; omega)).2
  refine this.trans ?_
  congr 1
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  simp only [List.getElem_drop, List.getElem_map, List.getElem_range]
  congr 1; omega

/-- the nodes of the levels `k0 .. k0 + c - 1` -/
def nodes (n k0 c : ℕ) : List (ℕ × ℕ × ℕ) := (List.range' k0 c).flatMap fun k => (idx n).map fun p => (k, p)
theorem idx_len (n : ℕ) : (idx n).length = cT n 0 n := by
  have := cT_eq (n := n) (f := fun i => (List.range (n - i)).map fun _ => 0) (fun i => by simp) 0 n (by omega)
  rw [← this, ← List.length_map (f := fun _ => 0) (as := idx n), idx_map n fun _ => 0]
theorem nodes_len (n k0 c : ℕ) : (nodes n k0 c).length = c * cT n 0 n := by
  unfold nodes
  simp only [List.length_flatMap, List.length_map, idx_len, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range']
theorem mem_nodes {n k0 c : ℕ} {x : ℕ × ℕ × ℕ} : x ∈ nodes n k0 c ↔ (k0 ≤ x.1 ∧ x.1 < k0 + c) ∧ x.2.1 + x.2.2 < n := by
  constructor
  · intro h
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    simp only [idx, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_range'_1] at hp hk
    obtain ⟨i, hi', j, hj, rfl⟩ := hp
    exact ⟨hk, by simp only; omega⟩
  · rintro ⟨h, h'⟩
    exact List.mem_flatMap.mpr ⟨x.1, List.mem_range'_1.mpr h, List.mem_map.mpr ⟨x.2, mem_idx h', rfl⟩⟩
theorem lvs_eq {h : ℕ → ℕ} {v : ℕ → ℕ × ℕ → ℕ} {R : List ℕ} (hv : ∀ r ∈ R, h r = ofB ((idx n).map (v r))) : ∀ (c k0 : ℕ), k0 + c ≤ R.length →
    lvs (cT n 0 n) h ((R.drop k0).take c) = ofB ((nodes n k0 c).map fun x => v (R.getD x.1 0) x.2)
  | 0, k0, _ => by simp [nodes, lvs]
  | c + 1, k0, hk => by
    have e : (R.drop k0).take (c + 1) = R.getD k0 0 :: (R.drop (k0 + 1)).take c := by
      rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.getD_eq_getElem _ _ (by omega)]
    rw [e]
    show force (R.getD k0 0) h + (lvs (cT n 0 n) h ((R.drop (k0 + 1)).take c)) <<< (36 * cT n 0 n) = _
    have e2 : nodes n k0 (c + 1) = ((idx n).map fun p => (k0, p)) ++ nodes n (k0 + 1) c := by unfold nodes; rw [List.range'_succ, List.flatMap_cons]
    rw [fast_force, hv _ (mg (by omega)), lvs_eq hv c (k0 + 1) (by omega), e2, List.map_append, ofB_append, List.length_map, List.length_map, idx_len, List.map_map]; rfl
theorem rd_lt (r i : ℕ) : rd r i < 68719476736 := by
  have e' : rd r i = min 4095 ((raw r i 7 - 274877906944) / 64) + 262144 * (4095 - min 3072 ((raw r i 8 + 63 - 274877906944) / 64)) := rfl
  have b0 : min 4095 ((raw r i 7 - 274877906944) / 64) ≤ 4095 := min_le_left _ _
  rw [e']; omega

variable {l d : List ℕ}
theorem sd_ok (sl : Small n l) (hd : d.length = l.length) {lv : (ℕ → ℕ) → ℕ} {p : ℕ × ℕ → ℕ}
    (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 68719476736) → lv g = ofB ((idx n).map fun x => g (p x))) {c k0 : ℕ} (hk : k0 + c ≤ l.length) {T : Sd}
    (h : sdOK (cT n 0 n) lv ((l.drop k0).take c) ((d.drop k0).take c) T = true) : SdOk l d (nodes n k0 c) (fun x => p x.2) T := by
  unfold sdOK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have U {c'} (hc : c' < 8) {t : ℕ} (h : Nat.beq t (lvs (cT n 0 n) (fun r => lv (upN c' r)) ((l.drop k0).take c)) = true) : t = ofB ((nodes n k0 c).map fun x => up c' (l.getD x.1 0) (p x.2)) := by
    rw [Nat.eq_of_beq_eq_true h]
    refine lvs_eq (R := l) (v := fun r x => up c' r (p x)) (fun r hr => ?_) c k0 hk
    rw [show upN c' r = up c' r by rw [upN_eq]]
    exact hl _ fun i hi => lt_of_le_of_lt (up_eq sl hr hi hc).2 (by norm_num)
  have L {c'} (hc : c' < 8) {t : ℕ} (h : Nat.beq t (lvs (cT n 0 n) (fun r => lv (lwN c' r)) ((l.drop k0).take c)) = true) : t = ofB ((nodes n k0 c).map fun x => lw c' (l.getD x.1 0) (p x.2)) := by
    rw [Nat.eq_of_beq_eq_true h]
    refine lvs_eq (R := l) (v := fun r x => lw c' r (p x)) (fun r hr => ?_) c k0 hk
    rw [show lwN c' r = lw c' r by rw [lwN_eq]]
    exact hl _ fun i hi => lt_of_le_of_lt (lw_eq sl hr hi hc).2 (by norm_num)
  refine ⟨U (by norm_num) h0, L (by norm_num) h1, U (by norm_num) h2, L (by norm_num) h3, U (by norm_num) h4, U (by norm_num) h5, L (by norm_num) h6, ?_⟩
  rw [Nat.eq_of_beq_eq_true h7]
  exact lvs_eq (R := d) (v := fun r x => rd r (p x)) (fun r _ => hl _ fun i _ => rd_lt r i) c k0 (by omega)

theorem block_ok (n0 : 0 < n) (ne : n ≤ 2 ^ e) (sl : Small n l) (hd : d.length = l.length) {c k0 : ℕ} (hk : k0 + c ≤ l.length) {B : Bk}
    (h : bOK n e (cT n 0 n) ((l.drop k0).take c) ((d.drop k0).take c) B = true) : BkOk n l d (nodes n k0 c) B := by
  unfold bOK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun x hx => ?_, sd_ok (p := fun x => x.1) sl hd (fun g _ => lv0_eq n0 ne g) hk h0,
    sd_ok (p := fun x => x.2) sl hd (fun g => lv1_eq n0 ne g) hk h1,
    sd_ok (p := fun x => n - 1 - x.1 - x.2) sl hd (fun g => lv2_eq n0 ne g) hk h2, ?_, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩
  · obtain ⟨a, b⟩ := mem_nodes.mp hx; exact ⟨by omega, b⟩
  · rw [on_eq, nodes_len, Nat.eq_of_beq_eq_true h3, List.length_take, List.length_drop, min_eq_left (by omega)]; rfl

/-- the block with the levels from `s q` on is in the list -/
def HasB (n e s : ℕ) (L : List Bk) (l d : List ℕ) (q : ℕ) : Prop := ∃ B ∈ L, bOK n e (cT n 0 n) ((l.drop (s * q)).take s) ((d.drop (s * q)).take s) B = true
theorem seg_spec {s : ℕ} : ∀ (L : List Bk) (c : ℕ) (l d : List ℕ), seg n e (cT n 0 n) s L c l d = true → ∀ q < c, HasB n e s L l d q
  | [], c, l, d, h, q, hq => by have := Nat.eq_of_beq_eq_true h; omega
  | B :: L, 0, l, d, h, q, hq => by omega
  | B :: L, c + 1, l, d, h, q, hq => by
    have h : and2 (bOK n e (cT n 0 n) (l.take s) (d.take s) B) (seg n e (cT n 0 n) s L c (l.drop s) (d.drop s)) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases q with
    | zero => exact ⟨B, List.mem_cons_self .., by simpa using h1⟩
    | succ q =>
      obtain ⟨B', m, b⟩ := seg_spec L c _ _ h2 q (by omega)
      refine ⟨B', List.mem_cons_of_mem _ m, ?_⟩
      rwa [List.drop_drop, List.drop_drop, show s + s * q = s * (q + 1) by ring] at b
theorem segs_spec {s a c : ℕ} {L : List Bk} (h : segs n e s L l d a c = true) (b : ∀ q < a, HasB n e s L l d q) : ∀ q < a + c, HasB n e s L l d q := fun q hq => by
  by_cases qa : q < a
  · exact b q qa
  · unfold segs at h
    simp only [fast_force] at h
    obtain ⟨B, m, h⟩ := seg_spec _ _ _ _ h (q - a) (by omega)
    refine ⟨B, List.mem_of_mem_drop m, ?_⟩
    rw [List.drop_drop, List.drop_drop] at h
    rwa [show Nat.mul s a + s * (q - a) = s * q by show s * a + _ = _; rw [← Nat.mul_add]; congr 1; omega] at h
theorem none_yet {s : ℕ} {L : List Bk} : ∀ q < 0, HasB n e s L l d q := fun q h => absurd h (Nat.not_lt_zero q)

/-- **All facts about a table in blocks.** `s`: levels of a block, `Q`: number of blocks -/
theorem good_of {c0 : ℝ} {m s Q : ℕ} {L : List Bk} (cov : Grid.Cov c0 m l) (m0 : 0 < m) (sl : Small (m + 1) l) (dil : Dil (m + 1) l d) (ne : m + 1 ≤ 2 ^ e) (s0 : 0 < s)
    (hQ : l.length ≤ s * Q) (h : ∀ q < Q, HasB (m + 1) e s L l d q) : Good c0 m l d L where
  cov := cov
  m0 := m0
  sl := sl
  len := dil.1
  dil := dil
  bk := fun k i j hk hij => by
    obtain ⟨B, hB, b⟩ := h (k / s) (Nat.div_lt_of_lt_mul (by omega))
    have e1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have e2 : k < s * (k / s) + s := by have := Nat.lt_mul_div_succ k s0; rwa [Nat.mul_add, mul_one] at this
    have tk (R : List ℕ) (hR : R.length = l.length) : (R.drop (s * (k / s))).take s = (R.drop (s * (k / s))).take (min s (l.length - s * (k / s))) := by
      rcases le_total s (l.length - s * (k / s)) with c | c
      · rw [min_eq_left c]
      · rw [min_eq_right c, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
    rw [tk l rfl, tk d dil.1] at b
    exact ⟨B, hB, _, block_ok (by omega) ne sl dil.1 (by omega) b, mem_nodes.mpr ⟨by simp only; omega, hij⟩⟩
end Tammes.CertK.Blk

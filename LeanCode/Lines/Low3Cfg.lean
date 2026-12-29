import Lines.Low3Sum
import Lines.ForbidSum

/-! # The sum over the tiles for a labelling that fits the data -/

noncomputable section
namespace Lines.Low3
open Finset Tammes Tammes.Hull27 Tammes.CertK Lines.Forbid
open Tammes.Hull27.Atlas (mem_nbr)
open Blk (Bk Good)
open scoped RealInnerProductSpace Classical
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {L : List Bk} {D : Dat} {S : Sys}

theorem sum_dart_revR (r : T.Regular) (F : Fin N → Fin N → ℝ) : ∑ x, ∑ u ∈ T.nbr x, F u x = ∑ x, ∑ u ∈ T.nbr x, F x u := by
  simp only [Atlas.nbr, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun u _ => ?_
  by_cases e : T.edge x u
  · rw [if_pos e, if_pos (r.rev e)]
  · rw [if_neg e, if_neg fun h => e (r.rev h)]
theorem sum_dart_anti (r : T.Regular) (F : Fin N → Fin N → ℝ) (h : ∀ x u, T.edge x u → F u x = -F x u) : ∑ x, ∑ u ∈ T.nbr x, F x u = 0 := by
  have a := sum_dart_revR r F
  have b : ∑ x, ∑ u ∈ T.nbr x, F u x = -∑ x, ∑ u ∈ T.nbr x, F x u := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [← sum_neg_distrib]; exact sum_congr rfl fun u hu => h x u (mem_nbr.mp hu)
  linarith

/-- a long edge -/
def Long (D : Dat) (c0 : ℝ) (Y : Fin N → V) (x u : Fin N) : Prop := (D.T : ℝ) ≤ 1024 * Rows.ex c0 Y x u
def kc (D : Dat) (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (v : Fin N) : ℕ := ((T.nbr v).filter fun u => Long D c0 Y v u).card
def oc (D : Dat) (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (v : Fin N) : ℕ := ((T.nbr v).filter fun u => Long D c0 Y u (T.turn v u)).card
/-- the label of a vertex of the class `cl v` -/
def lb (D : Dat) (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (cl : Fin N → ℕ) (v : Fin N) : ℕ := lbl D (cl v) (T.nbr v).card (kc D T c0 Y v) (oc D T c0 Y v)
def bi (D : Dat) (c0 : ℝ) (Y : Fin N → V) (e : Fin N → Fin N → ℕ) (x u : Fin N) : ℕ := bn (cuts D (e x u)) (1024 * Rows.ex c0 Y x u)

/-- a labelling that fits: classes of the vertices, codes of the darts (for the side of the tile on the left) -/
structure Cfg (S : Sys) (D : Dat) (T : Atlas N) (c0 : ℝ) (Y : Fin N → V) (cl : Fin N → ℕ) (e : Fin N → Fin N → ℕ) : Prop where
  rev : ∀ x u, T.edge x u → knd (e u x) = knd (e x u)
  sgn : ∀ x u, T.edge x u → S.un (knd (e x u)) = false → odd (e u x) = !odd (e x u)
  len : ∀ x u, T.edge x u → knd (e x u) < D.cut.length
  cod : ∀ x u, T.edge x u → e x u ∈ S.cod (cl x) (cl u)
  sum : ∀ x u y, T.Tri x u y → sumOK S (e x u) (e u y) (e y x) = true
  cnt : ∀ v k, (S.cnt (cl v)).getD k 0 ≠ 0 → ((T.nbr v).filter fun u => knd (e v u) = k).card = (S.cnt (cl v)).getD k 0
  lab : ∀ v, lb D T c0 Y cl v < D.lb.length

/-- the field `lab` from the test -/
theorem lab_lt {l : List (ℕ × ℕ × ℕ)} (h : labOK D l = true) {c lo hi : ℕ} (m : (c, lo, hi) ∈ l) {cl : Fin N → ℕ} {v : Fin N} (hc : cl v = c) (d : lo ≤ (T.nbr v).card) (d' : (T.nbr v).card ≤ hi) :
    lb D T c0 Y cl v < D.lb.length := by
  have a : ((List.range (Nat.succ hi)).all fun d => !Nat.ble lo d || (List.range (Nat.succ d)).all fun k => (List.range (Nat.succ d)).all fun o => Nat.blt (lbl D c d k o) D.lb.length) = true :=
    List.all_eq_true.mp h (c, lo, hi) m
  have b := List.all_eq_true.mp a (T.nbr v).card (List.mem_range.mpr (Nat.lt_succ_of_le d'))
  rw [Bool.or_eq_true, Bool.not_eq_true'] at b
  have e := b.resolve_left (by rw [Nat.ble_eq_true_of_le d]; simp)
  have f := List.all_eq_true.mp e (kc D T c0 Y v) (List.mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)))
  have g := List.all_eq_true.mp f (oc D T c0 Y v) (List.mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _)))
  rw [Nat.blt_eq] at g
  unfold lb; rw [hc]; exact g

theorem ex_symm (x u : Fin N) : Rows.ex c0 Y x u = Rows.ex c0 Y u x := by unfold Rows.ex; rw [real_inner_comm]
theorem long_symm {x u : Fin N} : Long D c0 Y x u ↔ Long D c0 Y u x := by unfold Long; rw [ex_symm]

theorem two_card {α : Type*} [DecidableEq α] (F : Finset α) (p : α → Prop) {u y : α} (hu : u ∈ F) (hy : y ∈ F) (ne : u ≠ y) :
    (if p u then 1 else 0) + (if p y then 1 else 0) ≤ (F.filter p).card ∧ (F.filter p).card + ((if p u then 0 else 1) + (if p y then 0 else 1)) ≤ F.card := by
  have key (q : α → Prop) [DecidablePred q] : (if q u then 1 else 0) + (if q y then 1 else 0) ≤ (F.filter q).card := by
    have : (({u, y} : Finset α).filter q).card ≤ (F.filter q).card := card_le_card (filter_subset_filter _ fun a ha => by
      rcases mem_insert.mp ha with rfl | ha
      · exact hu
      · rw [mem_singleton.mp ha]; exact hy)
    refine le_trans (le_of_eq ?_) this
    rw [card_filter, sum_pair ne]
  refine ⟨key p, ?_⟩
  have a := key fun x => ¬ p x
  have b := card_filter_add_card_filter_not (s := F) p
  have c (x : α) : (if ¬ p x then 1 else 0) = if p x then 0 else 1 := by split_ifs <;> rfl
  rw [c, c] at a
  omega

namespace Cfg
variable {cl : Fin N → ℕ} {e : Fin N → Fin N → ℕ} (C : Cfg S D T c0 Y cl e)
include C

theorem cutsOK (co : cutOK D = true) {x u : Fin N} (h : T.edge x u) : incr 0 (cuts D (e x u)) = true ∧ D.T ∈ cuts D (e x u) := by
  unfold cuts
  rw [List.getD_eq_getElem _ _ (C.len x u h)]
  have := List.all_eq_true.mp co _ (List.getElem_mem (C.len x u h))
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1, by simpa using this.2.1⟩

variable (H : IsHull T c0 Y R g) (s : Sep c0 Y) (hc : c0 < 1)
include H s hc
theorem ex0 {x u : Fin N} (h : T.edge x u) : 0 ≤ Rows.ex c0 Y x u := div_nonneg (sub_nonneg.mpr (s.2 x u (H.reg.ne h))) (by linarith)
theorem bin (co : cutOK D = true) {x u : Fin N} (h : T.edge x u) : IsBin 0 (cuts D (e x u)) (1024 * Rows.ex c0 Y x u) (bi D c0 Y e x u) :=
  bn_spec (C.cutsOK co h).1 (by have := C.ex0 H s hc h; positivity)
theorem lng_iff (co : cutOK D = true) {x u : Fin N} (h : T.edge x u) : lng D (e x u) (bi D c0 Y e x u) = decide (Long D c0 Y x u) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold lng Long
  rw [Nat.ble_eq]
  exact ((C.bin H s hc co h).2.2.2 _ (C.cutsOK co h).2).symm
theorem inF (co : cutOK D = true) {x u : Fin N} (h : T.edge x u) : InF (frm D (e x u) (bi D c0 Y e x u)) (xs c0 (R x u) (g x u)) := by
  have b := C.bin H s hc co h
  rw [ex_xs H h]
  unfold InF
  rw [(frm_lt co).2.1, (frm_lt co).2.2]
  exact ⟨b.2.1, b.2.2.1⟩
omit H s hc in
theorem fit (v : Fin N) : fits (cl v) (T.nbr v).card (kc D T c0 Y v) (oc D T c0 Y v) (Low3.lab D (lb D T c0 Y cl v)) = true := by
  have h := C.lab v
  unfold Low3.lab
  rw [List.getD_eq_getElem _ _ h]
  exact List.findIdx_getElem (w := h)
omit H s hc in
theorem fit' (v : Fin N) : (Low3.lab D (lb D T c0 Y cl v)).c = cl v ∧ ((Low3.lab D (lb D T c0 Y cl v)).dl ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ (Low3.lab D (lb D T c0 Y cl v)).dh) ∧
    ((Low3.lab D (lb D T c0 Y cl v)).kl ≤ kc D T c0 Y v ∧ kc D T c0 Y v ≤ (Low3.lab D (lb D T c0 Y cl v)).kh) ∧
    ((Low3.lab D (lb D T c0 Y cl v)).ol ≤ oc D T c0 Y v ∧ oc D T c0 Y v ≤ (Low3.lab D (lb D T c0 Y cl v)).oh) := by
  have := C.fit v
  unfold fits at this
  simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] using this

theorem corner (co : cutOK D = true) {x u y : Fin N} (t : T.Tri x u y) :
    adm (Low3.lab D (lb D T c0 Y cl x)) (lng D (e y x) (bi D c0 Y e y x)) (lng D (e x u) (bi D c0 Y e x u)) (lng D (e u y) (bi D c0 Y e u y)) = true := by
  obtain ⟨-, ⟨-, dh⟩, ⟨kl, kh⟩, ⟨ol, oh⟩⟩ := C.fit' x
  rw [C.lng_iff H s hc co t.xu, C.lng_iff H s hc co t.uy, C.lng_iff H s hc co t.yx]
  have xy := H.reg.rev t.yx
  have two := two_card (T.nbr x) (fun u => Long D c0 Y x u) (mem_nbr.mpr xy) (mem_nbr.mpr t.xu) (H.reg.ne t.uy).symm
  have one : (if Long D c0 Y u y then 1 else 0) ≤ oc D T c0 Y x ∧ oc D T c0 Y x + (if Long D c0 Y u y then 0 else 1) ≤ (T.nbr x).card := by
    have m : u ∈ T.nbr x := mem_nbr.mpr t.xu
    have tn : T.turn x u = y := t.a.next
    have b := card_filter_add_card_filter_not (s := T.nbr x) fun u => Long D c0 Y u (T.turn x u)
    unfold oc
    by_cases h : Long D c0 Y u y
    · have : 0 < ((T.nbr x).filter fun u => Long D c0 Y u (T.turn x u)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨m, by rw [tn]; exact h⟩⟩
      rw [if_pos h, if_pos h]; omega
    · have : 0 < ((T.nbr x).filter fun u => ¬ Long D c0 Y u (T.turn x u)).card := card_pos.mpr ⟨u, mem_filter.mpr ⟨m, by rw [tn]; exact h⟩⟩
      rw [if_neg h, if_neg h]; omega
  have sy : Long D c0 Y y x ↔ Long D c0 Y x y := long_symm
  have b (p : Prop) [Decidable p] : b1 (decide p) = (if p then 1 else 0) ∧ b1 (!decide p) = if p then 0 else 1 := by by_cases h : p <;> simp [b1, h]
  change _ ≤ kc D T c0 Y x ∧ kc D T c0 Y x + _ ≤ _ at two
  unfold adm
  simp only [Bool.and_eq_true, Nat.ble_eq]
  rw [(b _).1, (b _).1, (b _).1, (b _).2, (b _).2, (b _).2]
  simp only [sy]
  omega

theorem adm (co : cutOK D = true) {x u y : Fin N} (t : T.Tri x u y) :
    Adm S D (lb D T c0 Y cl x) (lb D T c0 Y cl u) (lb D T c0 Y cl y) (e x u) (e u y) (e y x) (bi D c0 Y e x u) (bi D c0 Y e u y) (bi D c0 Y e y x) where
  i' := C.lab x
  j' := C.lab u
  k' := C.lab y
  e' := by rw [(C.fit' x).1, (C.fit' u).1]; exact C.cod _ _ t.xu
  f' := by rw [(C.fit' u).1, (C.fit' y).1]; exact C.cod _ _ t.uy
  g' := by rw [(C.fit' y).1, (C.fit' x).1]; exact C.cod _ _ t.yx
  s' := C.sum _ _ _ t
  x' := List.mem_range.mpr (C.bin H s hc co t.xu).1
  y' := List.mem_range.mpr (C.bin H s hc co t.uy).1
  z' := List.mem_range.mpr (C.bin H s hc co t.yx).1
  a' := C.corner H s hc co t
  b' := C.corner H s hc co t.rot
  c' := C.corner H s hc co t.rot.rot
end Cfg
end Lines.Low3
end

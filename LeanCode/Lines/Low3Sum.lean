import Lines.Low3K
import Lines.ForbidTile
import Lines.GeoRing

/-! # Sums over the tiles with labels, kinds of edges and length bins: soundness

`Cfg`: a labelling of the vertices and of the sides of the tiles that fits the data. `Cfg.sum`: if the test accepts, the stars of all vertices and the charges of the kinds together are at most `12 λ`. -/

noncomputable section
namespace Lines.Low3
open Finset Tammes Tammes.Hull27 Tammes.CertK Lines.Forbid
open Tammes.Hull27.Atlas (mem_nbr)
open Blk (Bk Good)
open scoped RealInnerProductSpace Classical
variable {c0 : ℝ}

theorem tileB_sound {c : ℝ} {n : ℕ} {s d : List ℕ} {L : List Bk} (good : Good c n s d L) {F0 F1 F2 : ℕ} (h0 : F0 < 16777216) (h1 : F1 < 16777216) (h2 : F2 < 16777216) {f0 f1 f2 : Forbid.Side} {m : ℤ}
    (ok : tileB L F0 F1 F2 f0 f1 f2 m = true) : BoxBound c F0 F1 F2 f0 f1 f2 m := by
  simp only [tileB, ff_eq, an_iff, decide_eq_true_eq, Nat.ble_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at ok
  obtain ⟨⟨s0, s1, s2⟩, ⟨hm, hA, hB⟩, ok⟩ := ok
  replace hm : (((m + 17179869184).toNat : ℕ) : ℤ) = m + 17179869184 := hm
  generalize (m + 17179869184).toNat = M at *
  obtain ⟨C, hC⟩ : ∃ C : Row.Rw, C = ⟨0, pack f0.1 f1.1 f2.1, pack f0.2.2.2 f1.2.2.2 f2.2.2.2, pack f0.2.1 f1.2.1 f2.2.1, pack f0.2.2.1 f1.2.2.1 f2.2.2.1, 0, []⟩ := ⟨_, rfl⟩
  rw [← hC] at ok
  have cW : pack f0.1 f1.1 f2.1 = C.W := by rw [hC]
  have cb : pack f0.2.2.2 f1.2.2.2 f2.2.2.2 = C.b := by rw [hC]
  have cn : pack f0.2.1 f1.2.1 f2.2.1 = C.n := by rw [hC]
  have cq : pack f0.2.2.1 f1.2.2.1 f2.2.2.1 = C.q := by rw [hC]
  have hA' : nab f0 + (nab f1 + nab f2) ≤ 65535 := hA
  have b0 := parts ((Nat.le_add_right _ _).trans hA')
  have b1 := parts ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hA'))
  have b2 := parts ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans hA'))
  have W := fld f0.1 f1.1 f2.1 b0.1 b1.1 b2.1
  have b := fld f0.2.2.2 f1.2.2.2 f2.2.2.2 b0.2.1 b1.2.1 b2.2.1
  have u := fld f0.2.1 f1.2.1 f2.2.1 b0.2.2.1 b1.2.2.1 b2.2.2.1
  have q := fld f0.2.2.1 f1.2.2.1 f2.2.2.1 b0.2.2.2 b1.2.2.2 b2.2.2.2
  rw [cW] at W
  rw [cb] at b
  rw [cn] at u
  rw [cq] at q
  clear hC cW cb cn cq
  have l0 := lane C 0 f0 s0 W.1 b.1 u.1.1 q.1
  have l1 := lane C 20 f1 s1 W.2.1 b.2.1 u.2.1.1 q.2.1
  have l2 := lane C 40 f2 s2 W.2.2 b.2.2 u.2.2.1 q.2.2
  have B := Row.face_sound (C := C) (t := fr) good h0 h1 h2 (A := nab f0 + (nab f1 + nab f2))
    (show _ = Blk.ab (Row.Eo C 0) + (Blk.ab (Row.Eo C 20) + Blk.ab (Row.Eo C 40)) by rw [l0.2, l1.2, l2.2]) hA' hB ok
  change BoxBound c F0 F1 F2 (Blk.co (Row.Eo C 0) 1) (Blk.co (Row.Eo C 20) 1) (Blk.co (Row.Eo C 40) 1) _ at B
  rw [l0.1, l1.1, l2.1, hm, add_sub_cancel_right] at B
  exact B

/-! ### Bins -/
theorem incr_le : ∀ {l : List ℕ} {a : ℕ}, incr a l = true → ∀ b < l.length + 1, a ≤ (a :: l).getD b 0
  | [], a, _, b, hb => by obtain rfl : b = 0 := by simpa using hb
                          simp
  | c :: l, a, h, 0, _ => by simp
  | c :: l, a, h, b + 1, hb => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    have := incr_le h.2 b (by simpa using hb)
    simp only [List.getD_cons_succ]
    omega
theorem incr_mem : ∀ {l : List ℕ} {a : ℕ}, incr a l = true → ∀ c ∈ l, a < c
  | [], _, _, _, hc => by simp at hc
  | d :: l, a, h, c, hc => by
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans (incr_mem h.2 c hc)

/-- the bin of a real number: it is between two cuts, and exactly the cuts below it are at most the lower one -/
def IsBin (a : ℕ) (l : List ℕ) (X : ℝ) (b : ℕ) : Prop :=
  b < l.length + 1 ∧ (((a :: l).getD b 0 : ℕ) : ℝ) ≤ X ∧ ((l ++ [3072]).getD b 3072 = 3072 ∨ X ≤ (((l ++ [3072]).getD b 3072 : ℕ) : ℝ)) ∧ ∀ c ∈ l, ((c : ℝ) ≤ X ↔ c ≤ (a :: l).getD b 0)
theorem exists_bin : ∀ {l : List ℕ} {a : ℕ}, incr a l = true → ∀ {X : ℝ}, (a : ℝ) ≤ X → ∃ b, IsBin a l X b
  | [], a, _, X, hX => ⟨0, by simp, by simpa using hX, Or.inl (by simp), by simp⟩
  | c :: l, a, h, X, hX => by
    have h' := h
    simp only [incr, Bool.and_eq_true, Nat.blt_eq] at h
    by_cases q : (c : ℝ) ≤ X
    · obtain ⟨b, b0, b1, b2, b3⟩ := exists_bin h.2 q
      refine ⟨b + 1, by simpa using b0, by simpa using b1, by simpa using b2, fun d hd => ?_⟩
      rw [List.getD_cons_succ]
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨fun _ => incr_le h.2 b b0, fun _ => q⟩
      · exact b3 d hd
    · refine ⟨0, by simp, by simpa using hX, Or.inr (by simpa using (not_le.mp q).le), fun d hd => ?_⟩
      have k : c ≤ d := by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact le_rfl
        · exact (incr_mem h.2 d hd).le
      constructor
      · intro e; exact absurd ((Nat.cast_le.mpr k).trans e) q
      · intro e; simp at e; omega

def bn (l : List ℕ) (X : ℝ) : ℕ := if h : ∃ b, IsBin 0 l X b then Classical.choose h else 0
theorem bn_spec {l : List ℕ} (h : incr 0 l = true) {X : ℝ} (hX : 0 ≤ X) : IsBin 0 l X (bn l X) := by
  have := exists_bin h (a := 0) (X := X) (by simpa using hX)
  unfold bn; rw [dif_pos this]; exact Classical.choose_spec this

/-! ### All tiles from the sorted ones -/
section
variable {L : List Bk} {D : Dat} {S : Sys}

def TB (c0 : ℝ) (D : Dat) (i j k e f g x y z : ℕ) : Prop :=
  BoxBound c0 (frm D e x) (frm D f y) (frm D g z) (sd D (lab D i) (lab D j) e (look D e i j x)) (sd D (lab D j) (lab D k) f (look D f j k y)) (sd D (lab D k) (lab D i) g (look D g k i z))
    ((lab D i).p + (lab D j).p + (lab D k).p + (pay (lab D i) (lab D j) e (lng D e x) (look D e i j x) + pay (lab D j) (lab D k) f (lng D f y) (look D f j k y) +
      pay (lab D k) (lab D i) g (lng D g z) (look D g k i z)) + (ifl (lng D f y) (lab D i).h + ifl (lng D g z) (lab D j).h + ifl (lng D e x) (lab D k).h))

theorem bb_rot {F0 F1 F2 : ℕ} {f0 f1 f2 : Forbid.Side} {M : ℤ} (h : BoxBound c0 F0 F1 F2 f0 f1 f2 M) : BoxBound c0 F1 F2 F0 f1 f2 f0 M := fun R g0 g1 g2 t a b c => by
  have := h R g2 g0 g1 t.rot.rot c a b; linarith
theorem bb_swap {F0 F1 F2 : ℕ} {f0 f1 f2 : Forbid.Side} {M : ℤ} (h : BoxBound c0 F0 F1 F2 f0 f1 f2 M) : BoxBound c0 F2 F1 F0 f2 f1 f0 M := fun R g0 g1 g2 t a b c => by
  have := h R g2 g1 g0 t.swap c b a; linarith

theorem look_comm (e i j b : ℕ) : look D e i j b = look D e j i b := by unfold look; rw [show Nat.min i j = Nat.min j i from Nat.min_comm i j, show Nat.max i j = Nat.max j i from Nat.max_comm i j]
theorem sd_comm (a b : Lb) (e : ℕ) (x : Ed) : sd D a b e x = sd D b a e x := by unfold sd; rw [add_comm a.w]
theorem pay_comm (a b : Lb) (e : ℕ) (r : Bool) (x : Ed) : pay a b e r x = pay b a e r x := by unfold pay; rw [add_comm (cki a e), add_comm a.g]
theorem adm_comm (a : Lb) (r s o : Bool) : adm a r s o = adm a s r o := by unfold adm; rw [add_comm (b1 r), add_comm (b1 (!r))]
theorem TB.rot {i j k e f g x y z : ℕ} (h : TB c0 D i j k e f g x y z) : TB c0 D j k i f g e y z x := by
  have := bb_rot h
  unfold TB; convert this using 1; ring
theorem TB.swap {i j k e f g x y z : ℕ} (h : TB c0 D i j k e f g x y z) : TB c0 D k j i f e g y x z := by
  have := bb_rot (bb_swap h)
  unfold TB
  rw [look_comm f k j, look_comm e j i, look_comm g i k, sd_comm (lab D k), sd_comm (lab D j) (lab D i), sd_comm (lab D i) (lab D k), pay_comm (lab D k), pay_comm (lab D j) (lab D i), pay_comm (lab D i) (lab D k)]
  convert this using 1; ring

/-- what the geometry knows about a tile -/
structure Adm (S : Sys) (D : Dat) (i j k e f g x y z : ℕ) : Prop where
  i' : i < D.lb.length
  j' : j < D.lb.length
  k' : k < D.lb.length
  e' : e ∈ S.cod (lab D i).c (lab D j).c
  f' : f ∈ S.cod (lab D j).c (lab D k).c
  g' : g ∈ S.cod (lab D k).c (lab D i).c
  s' : sumOK S e f g = true
  x' : x ∈ bins D e
  y' : y ∈ bins D f
  z' : z ∈ bins D g
  a' : adm (lab D i) (lng D g z) (lng D e x) (lng D f y) = true
  b' : adm (lab D j) (lng D e x) (lng D f y) (lng D g z) = true
  c' : adm (lab D k) (lng D f y) (lng D g z) (lng D e x) = true

theorem Adm.rot {i j k e f g x y z : ℕ} (h : Adm S D i j k e f g x y z) : Adm S D j k i f g e y z x :=
  ⟨h.j', h.k', h.i', h.f', h.g', h.e', by have := h.s'; unfold sumOK at this ⊢; rw [← this]; congr 1; ring, h.y', h.z', h.x', h.b', h.c', h.a'⟩
theorem Adm.swap (sy : ∀ a b, S.cod a b = S.cod b a) {i j k e f g x y z : ℕ} (h : Adm S D i j k e f g x y z) : Adm S D k j i f e g y x z :=
  ⟨h.k', h.j', h.i', sy _ _ ▸ h.f', sy _ _ ▸ h.e', sy _ _ ▸ h.g', by have := h.s'; unfold sumOK at this ⊢; rw [← this]; congr 1; ring, h.y', h.x', h.z', adm_comm _ _ _ _ ▸ h.c', adm_comm _ _ _ _ ▸ h.b', adm_comm _ _ _ _ ▸ h.a'⟩

theorem frm_lt (co : cutOK D = true) {e x : ℕ} : frm D e x < 16777216 ∧ frm D e x % 4096 = lo D e x ∧ frm D e x / 4096 = hi D e x := by
  have all : ∀ a ∈ cuts D e, a < 3072 := fun a ha => by
    unfold cuts at ha
    by_cases h : knd e < D.cut.length
    · rw [List.getD_eq_getElem _ _ h] at ha
      have := List.all_eq_true.mp co _ (List.getElem_mem h)
      simp only [Bool.and_eq_true] at this
      simpa using List.all_eq_true.mp this.2.2 a ha
    · rw [List.getD_eq_default _ _ (not_lt.mp h)] at ha; simp at ha
  have g : ∀ (l : List ℕ) (d : ℕ), d ≤ 3072 → (∀ a ∈ l, a ≤ 3072) → ∀ b, l.getD b d ≤ 3072 := fun l d hd h b => by
    by_cases q : b < l.length
    · rw [List.getD_eq_getElem _ _ q]; exact h _ (List.getElem_mem q)
    · rw [List.getD_eq_default _ _ (not_lt.mp q)]; exact hd
  have h1 : lo D e x ≤ 3072 := g _ _ (by norm_num) (fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · norm_num
    · exact (all a ha).le) x
  have h2 : hi D e x ≤ 3072 := g _ _ le_rfl (fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · exact (all a ha).le
    · simp at ha; omega) x
  have q : frm D e x = lo D e x + 4096 * hi D e x := rfl
  rw [q]; omega

theorem tb_all {n : ℕ} {s d : List ℕ} (good : Good c0 n s d L) (co : cutOK D = true) (sy : ∀ a b, S.cod a b = S.cod b a) (ok : ∀ i < D.lb.length, tiles L D S i = true) {i j k e f g x y z : ℕ}
    (h : Adm S D i j k e f g x y z) : TB c0 D i j k e f g x y z := by
  refine of_sorted3 (Q := fun i j k => ∀ e f g x y z, Adm S D i j k e f g x y z → TB c0 D i j k e f g x y z) (fun i j k h e f g x y z a => (h g e f z x y a.rot.rot).rot)
    (fun i j k h e f g x y z a => (h f e g y x z (a.swap sy)).swap) (fun i j k ij jk e f g x y z a => ?_) i j k e f g x y z h
  have t := ok i a.i'
  simp only [tiles, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', triple] at t
  have nb {p q : ℕ} (h : p ≤ q) : ¬ Nat.ble p q = false := by rw [Nat.ble_eq_true_of_le h]; simp
  have t1 := ((t j (List.mem_range.mpr a.j')).resolve_left (nb ij) k (List.mem_range.mpr a.k')).resolve_left (nb jk) e a.e' f a.f' g a.g'
  have t2 := t1.resolve_left (by rw [a.s']; simp) x a.x' y a.y' z a.z'
  unfold tile at t2
  rw [a.a', a.b', a.c'] at t2
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at t2
  exact tileB_sound good (frm_lt co).1 (frm_lt co).1 (frm_lt co).1 t2
end
end Lines.Low3
end

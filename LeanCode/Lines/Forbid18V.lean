import Lines.Forbid18E

/-! # All vertices of a row at the same time: `vX` is sound -/

noncomputable section
open Finset
namespace Lines.Forbid.V18
open Lines.Forbid.G
variable {P m n : ℕ} {f g : ℕ → ℕ}

theorem Ls_lor (hP : 0 < P) (hf : ∀ u < m, f u < 2 ^ P) (hg : ∀ u < m, g u < 2 ^ P) : Nat.lor (Ls P m f) (Ls P m g) = Ls P m fun u => f u ||| g u := by
  apply Nat.eq_of_testBit_eq
  intro j
  show (Ls P m f ||| Ls P m g).testBit j = _
  rw [Nat.testBit_or, Ls_bit hP hf, Ls_bit hP hg, Ls_bit hP fun u hu => Nat.or_lt_two_pow (hf u hu) (hg u hu), Nat.testBit_or]
  cases decide (j / P < m) <;> simp
theorem one_mul' (x : ℕ) : Nat.mul (one n) x = Ls 128 n fun _ => x := by rw [one_eq, Ls_mul]; exact Ls_congr fun _ _ => Nat.one_mul x
/-- the sum of the lanes -/
theorem Ls_mod : Nat.mod (Ls 128 n f) 340282366920938463463374607431768211455 ≤ ∑ u ∈ range n, f u := by
  have e : Ls 128 n f = ∑ k ∈ range n, f k * (340282366920938463463374607431768211455 + 1) ^ k := by
    rw [show 340282366920938463463374607431768211455 + 1 = 2 ^ 128 by norm_num]
    exact sum_congr rfl fun k _ => by rw [← pow_mul]
  show Ls 128 n f % 340282366920938463463374607431768211455 ≤ _
  rw [e, dcong]
  exact Nat.mod_le _ _

/-! ### The value for one degree -/
theorem mmx (r a b : ℕ) : r * max a b = max (r * a) (r * b) := by
  rcases Nat.le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left r h)]
  · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left r h)]
theorem mmn (r a b : ℕ) : r * min a b = min (r * a) (r * b) := by
  rcases Nat.le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left r h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left r h)]
/-- `k` corners, weight `s`; the degree `d` has the price `p` and the weight `w` -/
def val (lo hi d p w k s : ℕ) : ℕ :=
  1237940039285380274899124224 - k * c39 + k * p + max ((s - w) * k * lo) ((s - w) * k * hi - (s - w) * (d * hi - 4117748322795520)) - min ((w - s) * k * hi) ((w - s) * (4117748322926592 - d * lo) + (w - s) * k * lo)
theorem val_cV {lo hi cw k s j d : ℕ} (k16 : k < 16) (hk : k ≤ d) (h1 : d * lo ≤ 4117748322926592) (h2 : 4117748322795520 ≤ d * hi) : val lo hi d (pV cw j) (wV cw j) k s = cV lo hi cw k s j d := by
  have e : cV lo hi cw k s j d = (1237940039285380274899124224 + k * pV cw j - k * c39 + (s - wV cw j) * e1V lo hi k d) - (wV cw j - s) * e2V lo hi k d := rfl
  have a1 : e1V lo hi k d = max (k * lo) (k * hi - (d * hi - 4117748322795520)) := by
    have : e1V lo hi k d = mx (k * lo) (4117748322795520 - (d - k) * hi) := rfl
    rw [this, mx_eq]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    rw [Nat.add_mul] at h2 ⊢
    have g : 4117748322795520 - t * hi = k * hi - (k * hi + t * hi - 4117748322795520) := by omega
    rw [g]
  have a2 : e2V lo hi k d = min (k * hi) (4117748322926592 - d * lo + k * lo) := by
    have : e2V lo hi k d = mn (k * hi) (4117748322926592 - (d - k) * lo) := rfl
    rw [this, mn_eq]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_sub_cancel_left]
    rw [Nat.add_mul] at h1 ⊢
    have g : 4117748322926592 - t * lo = 4117748322926592 - (k * lo + t * lo) + k * lo := by omega
    rw [g]
  have c : k * c39 ≤ 1237940039285380274899124224 := (Nat.mul_le_mul_right c39 (by omega : k ≤ 15)).trans (by decide)
  unfold val
  rw [e, a1, a2, mmx, mmn, Nat.mul_sub (s - wV cw j) (k * hi) (d * hi - 4117748322795520), Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  generalize k * c39 = x at *
  generalize k * pV cw j = y at *
  have g : 1237940039285380274899124224 - x + y = 1237940039285380274899124224 + y - x := by omega
  rw [g]
variable {lo hi d w p x : ℕ} {k s r : ℕ → ℕ}
theorem rP_eq (hs : ∀ v < n, s v < 65536) (hw : w < 65536) : rP (one n) (hh n) (Ls 128 n s) w = Ls 128 n fun v => s v - w := by
  unfold rP
  rw [one_mul']
  exact psub (fun v hv => (hs v hv).trans (by norm_num)) fun v _ => hw.le.trans (by norm_num)
theorem rN_eq (hs : ∀ v < n, s v < 65536) (hw : w < 65536) : rN (one n) (hh n) (Ls 128 n s) w = Ls 128 n fun v => w - s v := by
  unfold rN
  rw [one_mul']
  exact psub (fun v _ => hw.trans (by norm_num)) fun v hv => (hs v hv).le.trans (by norm_num)
theorem xP_eq (hk : ∀ v < n, k v < 16) (hr : ∀ v < n, r v < 65536) (hl : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62) (hx : x ≤ 2 ^ 70) :
    xP (one n) (hh n) (Ls 128 n k) (Ls 128 n r) lo hi x = Ls 128 n fun v => max (r v * k v * lo) (r v * k v * hi - r v * x) := by
  unfold xP
  rw [pk_eq hk fun v hv => (hr v hv).trans (by norm_num), Ls_mul, Ls_mul, Ls_mul]
  refine mxL_eq (fun v hv => ?_) fun v hv => ?_
  · have a : r v * k v * lo ≤ 65536 * 16 * 2 ^ 60 := Nat.mul_le_mul (Nat.mul_le_mul (hr v hv).le (hk v hv).le) hl
    have b : r v * x ≤ 65536 * 2 ^ 70 := Nat.mul_le_mul (hr v hv).le hx
    exact (Nat.add_le_add a b).trans (by norm_num)
  · have a : r v * k v * hi ≤ 65536 * 16 * 2 ^ 62 := Nat.mul_le_mul (Nat.mul_le_mul (hr v hv).le (hk v hv).le) hi62
    exact lt_of_le_of_lt a (by norm_num)
theorem xN_eq (hk : ∀ v < n, k v < 16) (hr : ∀ v < n, r v < 65536) (hl : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62) (hx : x ≤ 2 ^ 70) :
    xN (one n) (hh n) (Ls 128 n k) (Ls 128 n r) lo hi x = Ls 128 n fun v => min (r v * k v * hi) (r v * x + r v * k v * lo) := by
  unfold xN
  rw [pk_eq hk fun v hv => (hr v hv).trans (by norm_num), Ls_mul, Ls_mul, Ls_mul, Ls_add]
  refine mnL_eq (fun v hv => ?_) fun v hv => ?_
  · have a : r v * k v * hi ≤ 65536 * 16 * 2 ^ 62 := Nat.mul_le_mul (Nat.mul_le_mul (hr v hv).le (hk v hv).le) hi62
    exact lt_of_le_of_lt a (by norm_num)
  · have a : r v * k v * lo ≤ 65536 * 16 * 2 ^ 60 := Nat.mul_le_mul (Nat.mul_le_mul (hr v hv).le (hk v hv).le) hl
    have b : r v * x ≤ 65536 * 2 ^ 70 := Nat.mul_le_mul (hr v hv).le hx
    exact (Nat.add_le_add b a).trans (by norm_num)
theorem vl_eq (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hw : w < 65536) (hp : p ≤ 2 ^ 74) (hd : d < 256) (hl : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62) :
    vl (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Nat.sub (Nat.mul (one n) 1237940039285380274899124224) (Nat.mul (Ls 128 n k) c39)) lo hi d p w = Ls 128 n (fun v => val lo hi d p w (k v) (s v)) ∧
      ∀ v < n, val lo hi d p w (k v) (s v) < 2 ^ 127 := by
  have c : ∀ v < n, k v * c39 ≤ 15 * 5497558138880000000000 := fun v hv => Nat.mul_le_mul_right c39 (by have := hk v hv; omega)
  have q1 : ∀ v < n, s v - w < 65536 := fun v hv => by have := hs v hv; omega
  have q2 : ∀ v < n, w - s v < 65536 := fun v hv => by omega
  have x1 : d * hi - 4117748322795520 ≤ 2 ^ 70 := (Nat.sub_le _ _).trans ((Nat.mul_le_mul hd.le hi62).trans (by norm_num))
  have x2 : 4117748322926592 - d * lo ≤ 2 ^ 70 := (Nat.sub_le _ _).trans (by norm_num)
  have y1 : ∀ v < n, (w - s v) * k v * hi ≤ 65536 * 15 * 2 ^ 62 := fun v hv => Nat.mul_le_mul (Nat.mul_le_mul (q2 v hv).le (by have := hk v hv; omega)) hi62
  constructor
  · unfold vl
    rw [rP_eq hs hw, rN_eq hs hw, show Nat.sub (Nat.mul d hi) 4117748322795520 = d * hi - 4117748322795520 from rfl, show Nat.sub 4117748322926592 (Nat.mul d lo) = 4117748322926592 - d * lo from rfl,
      xP_eq hk q1 hl hi62 x1, xN_eq hk q2 hl hi62 x2, one_mul', Ls_mul, Ls_mul, Ls_sub fun v hv => (c v hv).trans (by norm_num), Ls_add, Ls_add]
    refine Ls_sub fun v hv => ?_
    have a := (min_le_left ((w - s v) * k v * hi) ((w - s v) * (4117748322926592 - d * lo) + (w - s v) * k v * lo)).trans (y1 v hv)
    have c := c v hv
    (try dsimp only)
    norm_num at a ⊢
    omega
  · intro v hv
    have a : (s v - w) * k v * lo ≤ 65536 * 16 * 2 ^ 60 := Nat.mul_le_mul (Nat.mul_le_mul (q1 v hv).le (hk v hv).le) hl
    have b : (s v - w) * k v * hi ≤ 65536 * 16 * 2 ^ 62 := Nat.mul_le_mul (Nat.mul_le_mul (q1 v hv).le (hk v hv).le) hi62
    have e : k v * p ≤ 16 * 2 ^ 74 := Nat.mul_le_mul (hk v hv).le hp
    have m : max ((s v - w) * k v * lo) ((s v - w) * k v * hi - (s v - w) * (d * hi - 4117748322795520)) ≤ 65536 * 16 * 2 ^ 62 := max_le (a.trans (by norm_num)) ((Nat.sub_le _ _).trans b)
    unfold val
    refine lt_of_le_of_lt (Nat.sub_le _ _) ?_
    norm_num at m e ⊢
    omega

/-! ### The vertices that can have the degree -/
theorem va_eq {l u q : ℕ → ℕ} {f : ℕ} (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hq : ∀ v < n, q v ≤ 1) (hf : f ≤ 1) (hd : d < 256) :
    va (one n) (hh n) (Ls 128 n l) (Ls 128 n u) (Ls 128 n q) d f = Ls 128 n fun v => (if l v ≤ d then 1 else 0) &&& ((if d ≤ u v then 1 else 0) &&& (q v ||| f)) := by
  have hd' : d < 2 ^ 127 := hd.trans (by norm_num)
  have o (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) < 2 ^ 128 := by split_ifs <;> norm_num
  have z (v : ℕ) (hv : v < n) : q v ||| f < 2 ^ 128 := Nat.or_lt_two_pow (lt_of_le_of_lt (hq v hv) (by norm_num)) (lt_of_le_of_lt hf (by norm_num))
  unfold va
  rw [one_mul', one_mul', ge_eq (fun _ _ => hd') fun v hv => (hl v hv).le, ge_eq hu fun _ _ => hd'.le, Ls_lor (by norm_num) (fun v hv => lt_of_le_of_lt (hq v hv) (by norm_num)) fun _ _ => lt_of_le_of_lt hf (by norm_num),
    Ls_land (by norm_num) (fun _ _ => o _) z, Ls_land (by norm_num) (fun _ _ => o _) fun _ _ => lt_of_le_of_lt Nat.and_le_left (o _)]
theorem ite_min {c : Prop} [Decidable c] (a b : ℕ) : (if c then min a b else a) ≤ a := by split_ifs; exacts [min_le_left _ _, le_rfl]
/-- one degree -/
theorem dg1_ok {l u q x : ℕ → ℕ} {cw N j m : ℕ} (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hd : d < 256) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hq : ∀ v < n, q v ≤ 1) (hx : ∀ v < n, x v ≤ 2 ^ 126) :
    ∃ y : ℕ → ℕ, dg1 (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Nat.sub (Nat.mul (one n) 1237940039285380274899124224) (Nat.mul (Ls 128 n k) c39)) (Ls 128 n l) (Ls 128 n u) (Ls 128 n q) lo hi cw N j d m (Ls 128 n x) = Ls 128 n y ∧
      ∀ v < n, y v ≤ x v ∧ (l v ≤ d → d ≤ u v → q v = 1 ∨ 1 ≤ m - dig 8 255 N d → y v ≤ val lo hi d (pV cw j) (wV cw j) (k v) (s v)) := by
  have hw : wV cw j < 65536 := by unfold wV; rw [mask16]; exact Nat.mod_lt _ (by norm_num)
  have hp : pV cw j ≤ 2 ^ 74 := (show pV cw j ≤ 1099511627775 * 10000000000 from Nat.mul_le_mul_right _ Nat.and_le_right).trans (by norm_num)
  obtain ⟨e, b⟩ := vl_eq (d := d) (p := pV cw j) hk hs hw hp hd hlo hi62
  have hf : 1 - (1 - (m - dig 8 255 N d)) ≤ 1 := Nat.sub_le _ _
  have hq1 : ∀ v < n, ((if l v ≤ d then 1 else 0) &&& ((if d ≤ u v then 1 else 0) &&& (q v ||| (1 - (1 - (m - dig 8 255 N d)))))) ≤ 1 := fun v _ => Nat.and_le_left.trans (by split_ifs <;> norm_num)
  refine ⟨fun v => if ((if l v ≤ d then 1 else 0) &&& ((if d ≤ u v then 1 else 0) &&& (q v ||| (1 - (1 - (m - dig 8 255 N d)))))) = 1 then min (x v) (val lo hi d (pV cw j) (wV cw j) (k v) (s v)) else x v, ?_, fun v hv => ⟨?_, fun h1 h2 h3 => ?_⟩⟩
  · unfold dg1
    rw [force_eq, e, show Nat.sub 1 (Nat.sub 1 (Nat.sub m (dig 8 255 N d))) = 1 - (1 - (m - dig 8 255 N d)) from rfl, va_eq hl hu hq hf hd]
    exact mna_eq (fun v hv => lt_of_le_of_lt (hx v hv) (by norm_num)) (fun v hv => (b v hv).le) hq1
  · exact ite_min _ _
  · have c : ((if l v ≤ d then 1 else 0) &&& ((if d ≤ u v then 1 else 0) &&& (q v ||| (1 - (1 - (m - dig 8 255 N d)))))) = 1 := by
      rw [if_pos h1, if_pos h2]
      have q1 := hq v hv
      have f1 := hf
      have o : q v = 1 ∨ 1 - (1 - (m - dig 8 255 N d)) = 1 := h3.imp id fun h => by omega
      generalize q v = a at *
      generalize 1 - (1 - (m - dig 8 255 N d)) = c at *
      interval_cases a <;> interval_cases c <;> first | rfl | (exfalso; omega)
    (try dsimp only)
    rw [if_pos c]
    exact min_le_right _ _

/-! ### All degrees -/
/-- `fd` takes all degrees of the family, one after the other -/
structure Vls (fd : Vl) (ds : List Dg) : Prop where
  fd : ∀ g a, fd g a = (vrL ds 0).foldr (fun t r => g t.1 t.2.1 t.2.2 r) a
  lt : ∀ t ∈ vrL ds 0, t.2.1 < 256
theorem fold_ok {l u q x : ℕ → ℕ} {cw N : ℕ} (hk : ∀ v < n, k v < 16) (hs : ∀ v < n, s v < 65536) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hq : ∀ v < n, q v ≤ 1) (hx : ∀ v < n, x v ≤ 2 ^ 126) : ∀ {ts : List (ℕ × ℕ × ℕ)}, (∀ t ∈ ts, t.2.1 < 256) →
    ∃ y : ℕ → ℕ, ts.foldr (fun t r => dg1 (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Nat.sub (Nat.mul (one n) 1237940039285380274899124224) (Nat.mul (Ls 128 n k) c39)) (Ls 128 n l) (Ls 128 n u) (Ls 128 n q) lo hi cw N t.1 t.2.1 t.2.2 r)
        (Ls 128 n x) = Ls 128 n y ∧
      ∀ v < n, y v ≤ x v ∧ ∀ t ∈ ts, l v ≤ t.2.1 → t.2.1 ≤ u v → q v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 N t.2.1 → y v ≤ val lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v) (s v)
  | [], _ => ⟨x, rfl, fun _ _ => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | t :: ts, h => by
    obtain ⟨y, e, hy⟩ := fold_ok (cw := cw) (N := N) hk hs hlo hi62 hl hu hq hx (ts := ts) fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain ⟨y', e', hy'⟩ := dg1_ok (cw := cw) (N := N) (j := t.1) (m := t.2.2) (x := y) hk hs (h t List.mem_cons_self) hlo hi62 hl hu hq fun v hv => (hy v hv).1.trans (hx v hv)
    refine ⟨y', by rw [List.foldr_cons, e]; exact e', fun v hv => ⟨(hy' v hv).1.trans (hy v hv).1, fun a ha h1 h2 h3 => ?_⟩⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (hy' v hv).2 h1 h2 h3
    · exact (hy' v hv).1.trans ((hy v hv).2 a ha h1 h2 h3)

/-! ### The tests -/
theorem I_eq : one n = Ls 128 n fun _ => 1 := one_eq n
theorem vX3_ok {fd : Vl} {Ds : List Dg} (F : Vls fd Ds) {l u q : ℕ → ℕ} {cw N : ℕ} {KK : ℕ → Bool} (hk : ∀ v < n, k v < 256) (hs : ∀ v < n, s v < 65536) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hl : ∀ v < n, l v < 2 ^ 127) (hu : ∀ v < n, u v < 2 ^ 127) (hq : ∀ v < n, q v ≤ 1)
    (h : vX3 fd lo hi cw N (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n l) (Ls 128 n u) (Ls 128 n q) KK = true) :
    (∀ v < n, 1 ≤ k v ∧ k v < 16 ∧ k v ≤ l v) ∧ ∃ y : ℕ → ℕ, (∀ v < n, y v ≤ 2 ^ 126 ∧ ∀ t ∈ vrL Ds 0, l v ≤ t.2.1 → t.2.1 ≤ u v → q v = 1 ∨ 1 ≤ t.2.2 - dig 8 255 N t.2.1 → y v ≤ val lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v) (s v)) ∧
      KK (Nat.mod (Ls 128 n y) 340282366920938463463374607431768211455) = true := by
  have k7 : ∀ v < n, k v < 2 ^ 127 := fun v hv => (hk v hv).trans (by norm_num)
  have i7 : ∀ v < n, (1 : ℕ) ≤ 2 ^ 127 := fun _ _ => by norm_num
  have i8 : ∀ v < n, (1 : ℕ) < 2 ^ 128 := fun _ _ => by norm_num
  have o (p : ℕ → Prop) [DecidablePred p] : ∀ v < n, (if p v then 1 else 0 : ℕ) < 2 ^ 128 := fun v _ => by split_ifs <;> norm_num
  have t {p : ℕ → Prop} [DecidablePred p] (e : (Ls 128 n fun v => if p v then 1 else 0) = one n) {v : ℕ} (hv : v < n) : p v := by
    rw [one_eq] at e
    have := Ls_inj (o p) i8 e hv
    by_contra c
    rw [if_neg c] at this
    exact absurd this (by norm_num)
  unfold vX3 at h
  obtain ⟨h1, h⟩ := and2_iff.mp h
  obtain ⟨h2, h⟩ := and2_iff.mp h
  obtain ⟨h3, h⟩ := and2_iff.mp h
  have h1 := beq_iff.mp h1
  have h2 := beq_iff.mp h2
  have h3 := beq_iff.mp h3
  have e1 : ge (one n) (hh n) (Ls 128 n k) (one n) = Ls 128 n fun v => if 1 ≤ k v then 1 else 0 := by
    have := ge_eq (a := k) (b := fun _ => 1) k7 i7
    rwa [← one_eq] at this
  rw [e1] at h1
  rw [ge_eq hl fun v hv => (k7 v hv).le] at h3
  rw [one_mul', Ls_land (by norm_num) (fun v hv => (k7 v hv).trans (by norm_num)) fun _ _ => by norm_num] at h2
  have h2 {v : ℕ} (hv : v < n) : k v < 16 := by
    have := Ls_inj (fun v hv => lt_of_le_of_lt Nat.and_le_left ((k7 v hv).trans (by norm_num))) (fun v hv => (k7 v hv).trans (by norm_num)) h2 hv
    (try dsimp only at this)
    rw [← this]
    exact lt_of_le_of_lt Nat.and_le_right (by norm_num)
  refine ⟨fun v hv => ⟨t h1 hv, h2 hv, t h3 hv⟩, ?_⟩
  rw [F.fd, one_mul' 85070591730234615865843651857942052864] at h
  obtain ⟨y, e, hy⟩ := fold_ok (cw := cw) (N := N) (x := fun _ => 85070591730234615865843651857942052864) (fun v hv => h2 hv) hs hlo hi62 hl hu hq (fun _ _ => by norm_num) F.lt
  rw [e] at h
  exact ⟨y, fun v hv => ⟨(hy v hv).1.trans (by norm_num), (hy v hv).2⟩, h⟩
theorem vX1_ok {fd : Vl} {Ds : List Dg} (F : Vls fd Ds) {D b : ℕ → ℕ} {cw N : ℕ} {KK : ℕ → Bool} (hn : n ≤ 32) (hk : ∀ v < n, k v < 256) (hs : ∀ v < n, s v < 65536) (hlo : lo ≤ 2 ^ 60) (hi62 : hi ≤ 2 ^ 62)
    (hD : ∀ v < n, D v < 256) (hb : ∀ v, b v < 2 ^ 42) (h : vX1 fd lo hi cw N (one n) (hh n) (Ls 128 n k) (Ls 128 n s) (Ls 128 n D) (Ls 128 32 b) KK = true) :
    (∀ v < n, 1 ≤ k v ∧ k v < 16 ∧ k v ≤ (if 1 ≤ D v then D v else b v)) ∧ ∃ y : ℕ → ℕ, (∀ v < n, y v ≤ 2 ^ 126 ∧ ∀ t ∈ vrL Ds 0, (if 1 ≤ D v then D v = t.2.1 else b v ≤ t.2.1 ∧ t.2.1 < 256 ∧ 1 ≤ t.2.2 - dig 8 255 N t.2.1) →
      y v ≤ val lo hi t.2.1 (pV cw t.1) (wV cw t.1) (k v) (s v)) ∧ KK (Nat.mod (Ls 128 n y) 340282366920938463463374607431768211455) = true := by
  have D7 : ∀ v < n, D v < 2 ^ 127 := fun v hv => (hD v hv).trans (by norm_num)
  have e1 : ge (one n) (hh n) (Ls 128 n D) (one n) = Ls 128 n fun v => if 1 ≤ D v then 1 else 0 := by
    have := ge_eq (a := D) (b := fun _ => 1) D7 fun _ _ => by norm_num
    rwa [← one_eq] at this
  have e2 : Nat.mul (Nat.sub (one n) (Ls 128 n fun v => if 1 ≤ D v then 1 else 0)) 255 = Ls 128 n fun v => if 1 ≤ D v then 0 else 255 := by
    rw [one_eq, Ls_sub fun v _ => by split_ifs <;> norm_num, Ls_mul]
    exact Ls_congr fun v _ => by split_ifs <;> norm_num
  have e3 : Nat.land (Ls 128 32 b) (Ls 128 n fun v => if 1 ≤ D v then 0 else 255) = Ls 128 n fun v => if 1 ≤ D v then 0 else b v % 256 := by
    rw [Ls_cut hn, Ls_land (by norm_num) (fun v _ => (hb v).trans (by norm_num)) fun v _ => by split_ifs <;> norm_num, Ls_cut hn]
    refine Ls_congr fun v _ => ?_
    split_ifs
    exacts [Nat.and_zero _, Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.and_zero _]
  unfold vX1 vX2 at h
  rw [e1, e2, e3, Ls_add, Ls_add] at h
  obtain ⟨h1, y, h2, h3⟩ := vX3_ok F hk hs hlo hi62 (l := fun v => D v + if 1 ≤ D v then 0 else b v % 256) (u := fun v => D v + if 1 ≤ D v then 0 else 255) (q := fun v => if 1 ≤ D v then 1 else 0)
    (fun v hv => by have := hD v hv; have := Nat.mod_lt (b v) (show 0 < 256 by norm_num); (try dsimp only); split_ifs <;> norm_num <;> omega)
    (fun v hv => by have := hD v hv; (try dsimp only); split_ifs <;> norm_num <;> omega) (fun v _ => by (try dsimp only); split_ifs <;> norm_num) h
  refine ⟨fun v hv => ⟨(h1 v hv).1, (h1 v hv).2.1, ?_⟩, y, fun v hv => ⟨(h2 v hv).1, fun t ht c => ?_⟩, h3⟩
  · have a := (h1 v hv).2.2
    (try dsimp only at a)
    have := Nat.mod_le (b v) 256
    split_ifs at a ⊢ <;> omega
  · refine (h2 v hv).2 t ht ?_ ?_ ?_
    all_goals (try dsimp only)
    all_goals have := Nat.mod_le (b v) 256
    · split_ifs at c ⊢ <;> omega
    · split_ifs at c ⊢ <;> omega
    · split_ifs at c ⊢
      · exact Or.inl rfl
      · exact Or.inr c.2.2

/-! ### All vertices -/
variable {C DD Z N cw V : ℕ} {Ds : List Dg} {pt : Pat} {R : Row} {fd : Vl}
/-- **The vertices of a row**, with the conclusion of `lpVG_ok` -/
theorem vX_ok (F : Vls fd Ds) (lh : lo ≤ hi) (hl : lo * 10000000000 ≤ 1152921504606846976) (hi62 : hi * 10000000000 ≤ 4611686018427387904) (hR : R.cls = clsS (mds Ds) cw)
    (hC : ∀ v, dig 8 255 C v = nc pt.faces v) (hD : ∀ v, dig 8 255 DD v = dgr pt.degs v) (hB : ∀ v < 32, bN Z v ≤ nb R v) (hN : ∀ d, dig 8 255 N d = ndg pt.degs d)
    (hd : ∀ e ∈ mds Ds, e.1 * (lo * 10000000000) ≤ 4117748322926592 ∧ 4117748322795520 ≤ e.1 * (hi * 10000000000)) (hs : ∀ a < n, R.s.getD a 0 = (dig 16 65535 V a : ℤ) - 32768)
    {K : ℕ → Bool} (h : vX fd (lo * 10000000000) (hi * 10000000000) cw N C DD Z n V K = true) :
    (∀ j < n, 1 ≤ nc pt.faces j) ∧ ∃ X', K X' = true ∧ (X' : ℤ) ≤ ∑ j ∈ range n, (low lo hi pt R j + 1237940039285380274899124224) := by
  unfold vX at h
  obtain ⟨hn, h⟩ := and2_iff.mp h
  have hn := ble_iff.mp hn
  have a8 (X v : ℕ) : X / 2 ^ (8 * v) % 2 ^ 8 = dig 8 255 X v := (dig_eq 8 X v).symm
  have a16 (X v : ℕ) : X / 2 ^ (16 * v) % 2 ^ 16 = dig 16 65535 X v := (dig_eq 16 X v).symm
  have eC : spr 8 120 (mk 8 n C) = Ls 128 n (nc pt.faces) := (sp_eq (by norm_num) (by norm_num) hn C).trans (Ls_congr fun v _ => (a8 C v).trans (hC v))
  have eD : spr 8 120 (mk 8 n DD) = Ls 128 n (dgr pt.degs) := (sp_eq (by norm_num) (by norm_num) hn DD).trans (Ls_congr fun v _ => (a8 DD v).trans (hD v))
  have eV : spr 16 112 (mk 16 n V) = Ls 128 n (dig 16 65535 V) := (sp_eq (by norm_num) (by norm_num) hn V).trans (Ls_congr fun v _ => a16 V v)
  have h : vX1 fd (lo * 10000000000) (hi * 10000000000) cw N (one n) (hh n) (spr 8 120 (mk 8 n C)) (spr 16 112 (mk 16 n V)) (spr 8 120 (mk 8 n DD)) (eN Z) K = true := h
  rw [eC, eD, eV, eN_eq] at h
  have k8 (v : ℕ) : nc pt.faces v < 256 := by rw [← hC, ← a8]; exact Nat.mod_lt _ (by norm_num)
  have d8 (v : ℕ) : dgr pt.degs v < 256 := by rw [← hD, ← a8]; exact Nat.mod_lt _ (by norm_num)
  have s8 (v : ℕ) : dig 16 65535 V v < 65536 := by rw [← a16]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨h1, y, h2, h3⟩ := vX1_ok F hn (fun v _ => k8 v) (fun v _ => s8 v) (hl.trans (by norm_num)) (hi62.trans (by norm_num)) (fun v _ => d8 v) (bN_lt Z) h
  refine ⟨fun j hj => (h1 j hj).1, _, h3, ?_⟩
  have key : ∀ v ∈ range n, (y v : ℤ) ≤ low lo hi pt R v + 1237940039285380274899124224 := by
    intro v hv
    have hv := mem_range.mp hv
    have l : low lo hi pt R v = lowT lo hi (may pt R v) ((dig 16 65535 V v : ℤ) - 32768) (nc pt.faces v) (clsS (mds Ds) cw) := by rw [← hs v hv, ← hR]; rfl
    rw [l]
    refine lowT_ge ?_ fun e he hm => ?_
    · have := (h2 v hv).1
      have : (y v : ℤ) ≤ 2 ^ 126 := by exact_mod_cast this
      exact this.trans (by norm_num)
    · obtain ⟨j, hj, rfl⟩ := cls_get he
      have ht := vrL_mem (o := 0) hj
      rw [Nat.zero_add] at ht
      have lt := F.lt _ ht
      (try dsimp only at lt)
      have md : ((Ds.getD j d0).d, (Ds.getD j d0).m) ∈ mds Ds := List.mem_map.mpr ⟨Ds.getD j d0, by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _, rfl⟩
      obtain ⟨d1, d2⟩ := hd _ md
      (try dsimp only at d1 d2)
      have b := hB v (by omega)
      have kl := (h1 v hv).2.2
      unfold may at hm
      (try dsimp only at hm)
      have c : (if 1 ≤ dgr pt.degs v then dgr pt.degs v = (Ds.getD j d0).d else bN Z v ≤ (Ds.getD j d0).d ∧ (Ds.getD j d0).d < 256 ∧ 1 ≤ (Ds.getD j d0).m - dig 8 255 N (Ds.getD j d0).d) ∧ nc pt.faces v ≤ (Ds.getD j d0).d := by
        cases z : Nat.beq (dgr pt.degs v) 0 with
        | true =>
          have z := beq_iff.mp z
          rw [z, show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, ble_iff, blt_iff] at hm
          rw [if_neg (by omega)] at kl ⊢
          rw [hN]
          exact ⟨⟨b.trans hm.1, lt, by omega⟩, kl.trans (b.trans hm.1)⟩
        | false =>
          rw [z, cond_false, beq_iff] at hm
          have z : dgr pt.degs v ≠ 0 := fun h => by rw [beq_iff.mpr h] at z; exact absurd z (by decide)
          rw [if_pos (by omega)] at kl ⊢
          exact ⟨hm, hm ▸ kl⟩
      have q := (h2 v hv).2 _ ht c.1
      (try dsimp only at q)
      rw [val_cV (h1 v hv).2.1 c.2 d1 d2] at q
      rw [← corr_cV lh hd hj (k8 v) c.2]
      exact_mod_cast q
  have s1 : ((Nat.mod (Ls 128 n y) 340282366920938463463374607431768211455 : ℕ) : ℤ) ≤ ((∑ u ∈ range n, y u : ℕ) : ℤ) := by exact_mod_cast Ls_mod
  refine s1.trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum key
end Lines.Forbid.V18
end
#print axioms Lines.Forbid.V18.vX_ok

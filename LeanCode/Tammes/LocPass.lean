import Tammes.LocLane
import Tammes.LocBox

/-! # Contraction steps, packed: soundness -/

noncomputable section
namespace Tammes.Loc.K.Ps
open Real

theorem mn_eq (a b : ℤ) : mn a b = min a b := by
  have := mn_le a b
  unfold mn at *
  split
  · next h => rw [le_iff] at h; omega
  · next h => rw [← Bool.not_eq_true, le_iff] at h; omega
theorem mx_eq (a b : ℤ) : mx a b = max a b := by
  unfold mx
  split
  · next h => rw [le_iff] at h; omega
  · next h => rw [← Bool.not_eq_true, le_iff] at h; omega

/-! ## a cell -/

theorem dv_eq (x y z : ℤ) : dv x y z = dval x y z := by
  show 79228162514264337593543950336 + 2 * (x * y * z) - 4294967296 * (x * x + y * y + z * z) = sc * sc * sc + 2 * (x * y * z) - sc * (x * x + y * y + z * z)
  unfold sc; ring

theorem nw_eq (d : ℤ) : ∀ (n : ℕ) (r : ℤ), ∃ v, ∀ k : ℤ → Bool, nw d n r k = k v
  | 0, r => ⟨r, fun _ => rfl⟩
  | n + 1, r => by
    obtain ⟨v, h⟩ := nw_eq d n (Int.ediv (Int.add r (Int.ediv 1461501637330902918203684832716283019655932542976 (Int.mul d r))) 2)
    exact ⟨v, fun k => by unfold nw; rw [fcI_eq]; exact h k⟩

theorem inC_iff {x : Iv} : inC x = true ↔ inside x = true := by
  unfold inC inside
  simp only [nd_iff, ltI_eq, leI_eq, decide_eq_true_eq, Bool.and_eq_true, lt_iff, le_iff]
  unfold sc
  tauto

theorem dC_sound {x y z : Iv} {k : ℕ → ℕ → Bool} (h : dC x y z k = true) :
    ∃ sl sh : ℕ, boxOk x y z sl sh = true ∧ sl ≤ 68719476736 ∧ sh ≤ 68719476736 ∧ k sl sh = true := by
  unfold dC at h
  simp only [nd_iff, fcI_eq, mnI_eq, mxI_eq, dv_eq] at h
  obtain ⟨hx, hy, hz, pos, h⟩ := h
  obtain ⟨r, hr⟩ := nw_eq (min (min (min (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (min (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (min (min (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (min (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))) 6 8589934592
  rw [hr] at h
  obtain ⟨s, hs⟩ := nw_eq (Int.ediv (Int.add (Int.mul 4 (max (max (max (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (max (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (max (max (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (max (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))))
      (Int.mul 4294967296 (Int.add (Int.add (sq x) (sq y)) (sq z)))) 4) 6 8589934592
  rw [hs] at h
  clear hr hs
  generalize Int.add r 2 = r at h
  generalize Int.sub s 2 = s at h
  cases r with
  | negSucc n => simp at h
  | ofNat sh =>
  cases s with
  | negSucc n => simp at h
  | ofNat sl =>
  simp only [nd_iff, ltI_eq, leI_eq, decide_eq_true_eq] at h pos
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨sl, sh, ?_, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h4, h6⟩
  unfold boxOk
  simp only [Bool.and_eq_true, lt_iff, le_iff]
  have lo : dlo x y z = min (min (min (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (min (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (min (min (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (min (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi))) := by unfold dlo; simp only [mn_eq]
  have hi : dhi x y z = Int.add (Int.mul 4 (max (max (max (dval x.lo y.lo z.lo) (dval x.lo y.lo z.hi)) (max (dval x.lo y.hi z.lo) (dval x.lo y.hi z.hi)))
    (max (max (dval x.hi y.lo z.lo) (dval x.hi y.lo z.hi)) (max (dval x.hi y.hi z.lo) (dval x.hi y.hi z.hi)))))
      (Int.mul 4294967296 (Int.add (Int.add (sq x) (sq y)) (sq z))) := by unfold dhi; simp only [mx_eq]; rfl
  have s5 : sc5 = 1461501637330902918203684832716283019655932542976 := by unfold sc5 sc; norm_num
  have s54 : 4 * sc5 = 5846006549323611672814739330865132078623730171904 := by rw [s5]; norm_num
  rw [lo, hi, s54, s5]
  exact ⟨⟨⟨⟨⟨⟨⟨inC_iff.mp hx, inC_iff.mp hy⟩, inC_iff.mp hz⟩, pos⟩, h1⟩, h2⟩, Int.natCast_nonneg sl⟩, h3⟩

theorem grp_eq (u v : ℤ) (y z : Iv) (k : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → Bool) :
    grp u v y z (Int.mul 8589934592 y.lo) (Int.mul 8589934592 y.hi) (Int.mul 8589934592 z.lo) (Int.mul 8589934592 z.hi) k
      = k (pt u v y.lo z.lo) (pt u v y.lo z.hi) (pt u v y.hi z.lo) (pt u v y.hi z.hi) := by
  unfold grp
  simp only [fcI_eq]
  have e (a b : ℤ) : (Int.ediv (Int.mul (Int.sub (Int.mul 8589934592 a) (Int.mul (Int.add u v) b)) 4294967296) (Int.mul 2 (Int.sub 18446744073709551616 (Int.mul u v))),
      Int.ediv (Int.mul (Int.sub (Int.mul 8589934592 b) (Int.mul (Int.add u v) a)) 4294967296) (Int.mul 2 (Int.sub 18446744073709551616 (Int.mul u v)))) = pt u v a b := by
    show ((8589934592 * a - (u + v) * b) * 4294967296 / (2 * (18446744073709551616 - u * v)), (8589934592 * b - (u + v) * a) * 4294967296 / (2 * (18446744073709551616 - u * v))) = _
    unfold pt sc
    have e1 (c : ℤ) : 2 * (4294967296 * c) = 8589934592 * c := by ring
    rw [e1, e1]
    norm_num
  rw [e, e, e, e]

/-! ## the lanes of a cell; `p`, `q`, `r`: weights plus `h` of the vertices `a, b, c` -/

theorem bi_sound {e : ℤ} {k : ℕ → Bool} (h : bi e k = true) : ∃ n : ℕ, (n : ℤ) = e + 34359738368 ∧ n ≤ 68719476736 ∧ k n = true := by
  unfold bi at h
  rw [show Int.add e 34359738368 = e + 34359738368 from rfl] at h
  rcases g : e + 34359738368 with n | n
  · rw [g] at h
    simp only [fc_eq, nd_iff] at h
    exact ⟨n, rfl, Nat.le_of_ble_eq_true h.1, h.2⟩
  · rw [g] at h; simp at h

/-- the constant of a lane -/
def cst (h q r : ℕ) : ℤ := 34359738368 * (q + r) + 68719476736 * h

variable {l : List ℕ} {p q r : ℕ → ℕ} {h : ℕ}

theorem lane_sound (hh : h ≤ 16777216) (hq : ∀ W ∈ l, q W < 2 * h) (hr : ∀ W ∈ l, r W < 2 * h) {e : ℤ × ℤ} {k : ℕ → Bool}
    (g : lane (ones l) h (pk l q) (pk l r) e k = true) :
    ∃ t : ℕ → ℕ, k (pk l t) = true ∧ ∀ W ∈ l, (t W : ℤ) = lin (q W - h) (r W - h) e + cst h (q W) (r W) ∧ t W < 9223372036854775808 := by
  unfold lane at g
  obtain ⟨a, ha, a1, g⟩ := bi_sound g
  obtain ⟨b, hb, b1, g⟩ := bi_sound g
  rw [fc_eq] at g
  have e1 : Nat.add (Nat.add (Nat.mul a (pk l q)) (Nat.mul b (pk l r))) (Nat.mul (Nat.mul h (Nat.sub 137438953472 (Nat.add a b))) (ones l))
      = pk l fun W => a * q W + b * r W + h * (137438953472 - (a + b)) := by
    show a * pk l q + b * pk l r + h * (137438953472 - (a + b)) * ones l = _
    rw [pk_mul, pk_mul, pk_add, pk_one, pk_add]
  rw [e1] at g
  refine ⟨_, g, fun W hW => ?_⟩
  have h1 := hq W hW
  have h2 := hr W hW
  have s : ((137438953472 - (a + b) : ℕ) : ℤ) = 137438953472 - (a + b) := by omega
  constructor
  · push_cast
    rw [s, ha, hb]
    unfold lin cst
    ring
  · have m1 : a * q W ≤ 68719476736 * 33554432 := Nat.mul_le_mul a1 (by omega)
    have m2 : b * r W ≤ 68719476736 * 33554432 := Nat.mul_le_mul b1 (by omega)
    have m3 : h * (137438953472 - (a + b)) ≤ 16777216 * 137438953472 := Nat.mul_le_mul hh (by omega)
    omega

/-- the bounds of a list of control points in a lane -/
def Bd (l : List ℕ) (q r : ℕ → ℕ) (h : ℕ) (P : List (ℤ × ℤ)) (f g : ℕ → ℕ) : Prop :=
  ∀ W ∈ l, f W < 9223372036854775808 ∧ g W < 9223372036854775808 ∧
    ∀ e ∈ P, (f W : ℤ) ≤ lin (q W - h) (r W - h) e + cst h (q W) (r W) ∧ lin (q W - h) (r W - h) e + cst h (q W) (r W) ≤ g W

theorem four_sound (hh : h ≤ 16777216) (hq : ∀ W ∈ l, q W < 2 * h) (hr : ∀ W ∈ l, r W < 2 * h) {e1 e2 e3 e4 : ℤ × ℤ} {k : ℕ → ℕ → Bool}
    (g : four (HB * ones l) (ones l) h (pk l q) (pk l r) e1 e2 e3 e4 k = true) : ∃ f g : ℕ → ℕ, Bd l q r h [e1, e2, e3, e4] f g ∧ k (pk l f) (pk l g) = true := by
  unfold four at g
  obtain ⟨t1, g, h1⟩ := lane_sound hh hq hr g
  obtain ⟨t2, g, h2⟩ := lane_sound hh hq hr g
  obtain ⟨t3, g, h3⟩ := lane_sound hh hq hr g
  obtain ⟨t4, g, h4⟩ := lane_sound hh hq hr g
  have b : 9223372036854775808 < HB := by unfold HB; norm_num
  rw [mm_eq (fun W hW => (h1 W hW).2.trans b) fun W hW => (h2 W hW).2.trans b, mm_eq (fun W hW => (h3 W hW).2.trans b) fun W hW => (h4 W hW).2.trans b,
    mm_eq (fun W hW => (min_le_left _ _).trans_lt ((h1 W hW).2.trans b)) fun W hW => (min_le_left _ _).trans_lt ((h3 W hW).2.trans b),
    mm_eq (fun W hW => max_lt ((h1 W hW).2.trans b) ((h2 W hW).2.trans b)) fun W hW => max_lt ((h3 W hW).2.trans b) ((h4 W hW).2.trans b)] at g
  refine ⟨_, _, fun W hW => ?_, g⟩
  have a1 := h1 W hW
  have a2 := h2 W hW
  have a3 := h3 W hW
  have a4 := h4 W hW
  refine ⟨by omega, by omega, fun e he => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · rw [← a1.1]; omega
  · rw [← a2.1]; omega
  · rw [← a3.1]; omega
  · rw [← a4.1]; omega

theorem least_ge (wb wc m : ℤ) : ∀ {P : List (ℤ × ℤ)}, (∀ e ∈ P, m ≤ lin wb wc e) → m ≤ big → m ≤ least wb wc P
  | [], _, h => h
  | e :: P, a, h => by
    unfold least; rw [mn_eq]
    exact le_min (a e List.mem_cons_self) (least_ge wb wc m (fun x hx => a x (List.mem_cons_of_mem _ hx)) h)
theorem most_le (wb wc m : ℤ) : ∀ {P : List (ℤ × ℤ)}, (∀ e ∈ P, lin wb wc e ≤ m) → -big ≤ m → most wb wc P ≤ m
  | [], _, h => h
  | e :: P, a, h => by
    unfold most; rw [mx_eq]
    exact max_le (a e List.mem_cons_self) (most_le wb wc m (fun x hx => a x (List.mem_cons_of_mem _ hx)) h)

/-- the constant `D` of a corner -/
def dl (p q r : ℕ → ℕ) (h W : ℕ) : ℕ := 34359738368 * (q W + r W) + h * 68719476736 + 4294967296 * p W

theorem scaleLo_ge {g G : ℤ} {sl sh : ℕ} (h : g ≤ G) : min (g * sl) (g * sh) ≤ scaleLo G sl sh := by
  unfold scaleLo
  split
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _))
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _))
theorem scaleHi_le {g G : ℤ} {sl sh : ℕ} (h : G ≤ g) : scaleHi G sl sh ≤ max (g * sl) (g * sh) := by
  unfold scaleHi
  split
  · exact (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)).trans (le_max_left _ _)

theorem ab_le {a h : ℤ} (h1 : -h ≤ a) (h2 : a ≤ h) : ab a ≤ h := by unfold ab; rw [mx_eq]; omega

/-- the lower lane of a cell -/
theorem lo_arith {f P D h p le b c cs : ℤ} (hP : P = f + (4611686018427387904 + h * 4294967296 - 2 * h) - D) (hD : D = cs + 4294967296 * p) (hb : b ≤ h) (hc : c ≤ h)
    (hle : P - 4611686018427387904 + 2 * h + (p - h) * sc ≤ big → P - 4611686018427387904 + 2 * h + (p - h) * sc ≤ le)
    (h0 : 0 ≤ h) (h1 : h ≤ 16777216) (hp : p < 2 * h) (hP1 : P < 18446744073709551616) : P - 4611686018427387904 ≤ le - (b + c) - (p - h) * sc := by
  have := hle (by unfold sc big; omega)
  omega
theorem hi_arith {f P D h p le b c cs : ℤ} (hP : P = f + (4611686018427387904 + h * 4294967296 + 2 * h) - D) (hD : D = cs + 4294967296 * p) (hb : b ≤ h) (hc : c ≤ h)
    (hle : -big ≤ P - 4611686018427387904 - 2 * h + (p - h) * sc → le ≤ P - 4611686018427387904 - 2 * h + (p - h) * sc)
    (h0 : 0 ≤ h) (h1 : h ≤ 16777216) (hp : 0 ≤ p) (hP1 : 0 ≤ P) : le + (b + c) - (p - h) * sc ≤ P - 4611686018427387904 := by
  have := hle (by unfold sc big; omega)
  omega
theorem cast3 {x : ℕ} {a b d : ℕ} (h : x = a + b - d) (hd : d ≤ a + b) : (x : ℤ) = a + b - d := by omega
theorem cast3' (h : ℕ) : ((4611686018427387904 + h * 4294967296 - 2 * h : ℕ) : ℤ) = 4611686018427387904 + h * 4294967296 - 2 * h := by omega

theorem cellL_sound (hh : h ≤ 16777216) (hp : ∀ W ∈ l, p W < 2 * h) (hq : ∀ W ∈ l, q W < 2 * h) (hr : ∀ W ∈ l, r W < 2 * h) {x y z : Iv} {k : ℕ → ℕ → Bool}
    (g : cellL (HB * ones l) (ones l) h (pk l q) (pk l r) (pk l (dl p q r h)) x y z k = true) :
    ∃ sl sh : ℕ, boxOk x y z sl sh = true ∧ ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W < 2535301200456458802993406410752 ∧ g W < 2535301200456458802993406410752 ∧
      ∀ na nb nc : ℕ, (f W : ℤ) - 1267650600228229401496703205376 ≤ flo ⟨na, nb, nc, pts x y z, sl, sh⟩ (p W - h) (q W - h) (r W - h) ∧
        fhi ⟨na, nb, nc, pts x y z, sl, sh⟩ (p W - h) (q W - h) (r W - h) ≤ (g W : ℤ) - 1267650600228229401496703205376 := by
  unfold cellL at g
  obtain ⟨sl, sh, box, l1, l2, g⟩ := dC_sound g
  refine ⟨sl, sh, box, ?_⟩
  simp only [fcI_eq, grp_eq] at g
  obtain ⟨f1, g1, b1, g⟩ := four_sound hh hq hr g
  obtain ⟨f2, g2, b2, g⟩ := four_sound hh hq hr g
  obtain ⟨f3, g3, b3, g⟩ := four_sound hh hq hr g
  have big1 : 9223372036854775808 < HB := by unfold HB; norm_num
  have big2 : 2535301200456458802993406410752 < HB := by unfold HB; norm_num
  rw [mm_eq (fun W hW => (b1 W hW).1.trans big1) fun W hW => (b2 W hW).1.trans big1,
    mm_eq (fun W hW => (min_le_left _ _).trans_lt ((b1 W hW).1.trans big1)) fun W hW => (b3 W hW).1.trans big1,
    mm_eq (fun W hW => (b1 W hW).2.1.trans big1) fun W hW => (b2 W hW).2.1.trans big1,
    mm_eq (fun W hW => max_lt ((b1 W hW).2.1.trans big1) ((b2 W hW).2.1.trans big1)) fun W hW => (b3 W hW).2.1.trans big1] at g
  simp only [fc_eq, nadd, nmul, nsub] at g
  have hl (W) (hW : W ∈ l) : dl p q r h W ≤ 4611686018427387904 := by
    have := hp W hW; have := hq W hW; have := hr W hW; unfold dl; omega
  have e1 : (pk l fun W => min (min (f1 W) (f2 W)) (f3 W)) + (4611686018427387904 + h * 4294967296 - 2 * h) * ones l - pk l (dl p q r h)
      = pk l fun W => min (min (f1 W) (f2 W)) (f3 W) + (4611686018427387904 + h * 4294967296 - 2 * h) - dl p q r h W := by
    rw [pk_one, pk_add]; exact pk_sub fun W hW => by have := hl W hW; omega
  have e2 : (pk l fun W => max (max (g1 W) (g2 W)) (g3 W)) + (4611686018427387904 + h * 4294967296 + 2 * h) * ones l - pk l (dl p q r h)
      = pk l fun W => max (max (g1 W) (g2 W)) (g3 W) + (4611686018427387904 + h * 4294967296 + 2 * h) - dl p q r h W := by
    rw [pk_one, pk_add]; exact pk_sub fun W hW => by have := hl W hW; omega
  rw [e1, e2] at g
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ, P = fun W => min (min (f1 W) (f2 W)) (f3 W) + (4611686018427387904 + h * 4294967296 - 2 * h) - dl p q r h W := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℕ, Q = fun W => max (max (g1 W) (g2 W)) (g3 W) + (4611686018427387904 + h * 4294967296 + 2 * h) - dl p q r h W := ⟨_, rfl⟩
  rw [← hP, ← hQ] at g
  have P1 (W) (hW : W ∈ l) : P W < 18446744073709551616 := by have := b1 W hW; have := hl W hW; rw [hP]; dsimp only; omega
  have Q1 (W) (hW : W ∈ l) : Q W < 18446744073709551616 := by have := b1 W hW; have := b2 W hW; have := b3 W hW; have := hl W hW; rw [hQ]; dsimp only; omega
  have ee (s : ℕ) (R : ℕ → ℕ) : pk l R * s + (1267650600228229401496703205376 - 4611686018427387904 * s) * ones l
      = pk l fun W => s * R W + (1267650600228229401496703205376 - 4611686018427387904 * s) := by
    rw [mul_comm, pk_mul, pk_one, pk_add]
  have lt (s : ℕ) (hs : s ≤ 68719476736) (R : ℕ) (hR : R < 18446744073709551616) :
      s * R + (1267650600228229401496703205376 - 4611686018427387904 * s) < 2535301200456458802993406410752 := by
    have : s * R ≤ 68719476736 * 18446744073709551615 := Nat.mul_le_mul hs (by omega)
    omega
  have val (s : ℕ) (hs : s ≤ 68719476736) (R : ℕ) : ((s * R + (1267650600228229401496703205376 - 4611686018427387904 * s) : ℕ) : ℤ)
      = ((R : ℤ) - 4611686018427387904) * s + 1267650600228229401496703205376 := by
    have : ((1267650600228229401496703205376 - 4611686018427387904 * s : ℕ) : ℤ) = 1267650600228229401496703205376 - 4611686018427387904 * s := by omega
    push_cast; rw [this]; ring
  rw [ee, ee, ee, ee, mm_eq (fun W hW => (lt sl l1 _ (P1 W hW)).trans big2) fun W hW => (lt sh l2 _ (P1 W hW)).trans big2,
    mm_eq (fun W hW => (lt sl l1 _ (Q1 W hW)).trans big2) fun W hW => (lt sh l2 _ (Q1 W hW)).trans big2] at g
  refine ⟨_, _, g, fun W hW => ⟨(min_le_left _ _).trans_lt (lt sl l1 _ (P1 W hW)), max_lt (lt sl l1 _ (Q1 W hW)) (lt sh l2 _ (Q1 W hW)), fun na nb nc => ?_⟩⟩
  have w1 := hp W hW
  have w2 := hq W hW
  have w3 := hr W hW
  have a2 : ab ((q W : ℤ) - h) ≤ h := ab_le (by omega) (by omega)
  have a3 : ab ((r W : ℤ) - h) ≤ h := ab_le (by omega) (by omega)
  have B1 := b1 W hW
  have B2 := b2 W hW
  have B3 := b3 W hW
  have hD : (dl p q r h W : ℤ) = cst h (q W) (r W) + 4294967296 * p W := by unfold dl cst; push_cast; ring
  have pt (e) (he : e ∈ pts x y z) : (min (min (f1 W) (f2 W)) (f3 W) : ℤ) ≤ lin (q W - h) (r W - h) e + cst h (q W) (r W) ∧
      lin (q W - h) (r W - h) e + cst h (q W) (r W) ≤ (max (max (g1 W) (g2 W)) (g3 W) : ℤ) := by
    have he' : e ∈ [pt x.lo x.lo y.lo z.lo, pt x.lo x.lo y.lo z.hi, pt x.lo x.lo y.hi z.lo, pt x.lo x.lo y.hi z.hi] ∨
        e ∈ [pt x.lo x.hi y.lo z.lo, pt x.lo x.hi y.lo z.hi, pt x.lo x.hi y.hi z.lo, pt x.lo x.hi y.hi z.hi] ∨
        e ∈ [pt x.hi x.hi y.lo z.lo, pt x.hi x.hi y.lo z.hi, pt x.hi x.hi y.hi z.lo, pt x.hi x.hi y.hi z.hi] := by
      have e3 : pts x y z = [pt x.lo x.lo y.lo z.lo, pt x.lo x.lo y.lo z.hi, pt x.lo x.lo y.hi z.lo, pt x.lo x.lo y.hi z.hi] ++
        ([pt x.lo x.hi y.lo z.lo, pt x.lo x.hi y.lo z.hi, pt x.lo x.hi y.hi z.lo, pt x.lo x.hi y.hi z.hi] ++
        [pt x.hi x.hi y.lo z.lo, pt x.hi x.hi y.lo z.hi, pt x.hi x.hi y.hi z.lo, pt x.hi x.hi y.hi z.hi]) := rfl
      rwa [e3, List.mem_append, List.mem_append] at he
    rcases he' with he | he | he
    · have := B1.2.2 e he; omega
    · have := B2.2.2 e he; omega
    · have := B3.2.2 e he; omega
  have dle := hl W hW
  have PW : (P W : ℤ) = ((min (min (f1 W) (f2 W)) (f3 W) : ℕ) : ℤ) + (4611686018427387904 + h * 4294967296 - 2 * h) - dl p q r h W := by
    rw [← cast3', ← Nat.cast_add, ← Nat.cast_sub (by omega), hP]
  have QW : (Q W : ℤ) = ((max (max (g1 W) (g2 W)) (g3 W) : ℕ) : ℤ) + (4611686018427387904 + h * 4294967296 + 2 * h) - dl p q r h W := by
    have : ((4611686018427387904 + h * 4294967296 + 2 * h : ℕ) : ℤ) = 4611686018427387904 + h * 4294967296 + 2 * h := by push_cast; ring
    rw [← this, ← Nat.cast_add, ← Nat.cast_sub (by omega), hQ]
  have p1 : (P W : ℤ) < 18446744073709551616 := by exact_mod_cast P1 W hW
  have h0 : (h : ℤ) ≤ 16777216 := by exact_mod_cast hh
  have w1' : (p W : ℤ) < 2 * h := by exact_mod_cast w1
  have lo : (P W : ℤ) - 4611686018427387904 ≤ least (q W - h) (r W - h) (pts x y z) - (ab (q W - h) + ab (r W - h)) - (p W - h) * sc := by
    refine lo_arith PW hD a2 a3 (fun g => least_ge _ _ _ (fun e he => ?_) g) (Int.natCast_nonneg h) h0 w1' p1
    have := (pt e he).1
    rw [PW, hD]; push_cast; unfold sc
    linarith only [this]
  have hi : most (q W - h) (r W - h) (pts x y z) + (ab (q W - h) + ab (r W - h)) - (p W - h) * sc ≤ (Q W : ℤ) - 4611686018427387904 := by
    refine hi_arith QW hD a2 a3 (fun g => most_le _ _ _ (fun e he => ?_) g) (Int.natCast_nonneg h) h0 (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    have := (pt e he).2
    rw [QW, hD]; push_cast; unfold sc
    linarith only [this]
  constructor
  · have := scaleLo_ge (sl := sl) (sh := sh) lo
    rw [Nat.cast_min, val sl l1, val sh l2, min_add_add_right, add_sub_cancel_right]
    exact this
  · have := scaleHi_le (sl := sl) (sh := sh) hi
    rw [Nat.cast_max, val sl l1, val sh l2, max_add_add_right, add_sub_cancel_right]
    exact this

/-! ## the real numbers in the lanes -/

/-- the weight plus `h` -/
def wo (m v W : ℕ) : ℕ := (W >>> (m * v)) % 2 ^ m
/-- the weights of a row -/
def wr (m : ℕ) (W v : ℕ) : ℝ := ((wo m v W : ℤ) - (2 ^ (m - 1) : ℕ) : ℤ)

theorem ivC_eq (a : Iv) (k : Iv → Bool) : ivC a k = k a := by unfold ivC; rw [fcI_eq, fcI_eq]

section real
variable {Con : ℕ → ℕ → Bool} {X Y : ℕ → V} {m : ℕ}

/-- a corner on the piece `j` -/
def Ft (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (m : ℕ) (ξ : ℕ → Bool → ℕ → ℝ) (t : Tm) (W j : ℕ) : ℝ :=
  Fg (wr m W) (pth Con X Y (Con t.k.b t.k.c) (ξ W (Con t.k.b t.k.c) j)) (tri t.k)

theorem wo_lt (m v W : ℕ) (hm : 0 < m) : wo m v W < 2 * 2 ^ (m - 1) := by
  have : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ']; congr 1; omega
  rw [this]; exact Nat.mod_lt _ (by positivity)

theorem pieces_sound (hm : 0 < m) (hm' : m ≤ 25) {t : Tm} {st : List Iv} (v : Val Con X Y t.k) (w : Now X Y t st) {n : ℕ} (hn : 0 < n) {ξ : ℕ → Bool → ℕ → ℝ}
    (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) :
    ∀ (j : ℕ) (_ : j ≤ n) (L U : ℕ → ℕ) (k : ℕ → ℕ → Bool),
      pieces (HB * ones l) (ones l) (2 ^ (m - 1)) (pk l (wo m t.k.b)) (pk l (wo m t.k.c)) (pk l (dl (wo m t.k.a) (wo m t.k.b) (wo m t.k.c) (2 ^ (m - 1)))) t st n j (pk l L) (pk l U) k = true →
      ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W ≤ L W + j * 2535301200456458802993406410752 ∧ g W ≤ U W + j * 2535301200456458802993406410752 ∧
        (f W : ℝ) - L W - j * 1267650600228229401496703205376 ≤ (∑ i ∈ Finset.range j, Ft Con X Y m ξ t W i) * u ^ 2 ∧
        (∑ i ∈ Finset.range j, Ft Con X Y m ξ t W i) * u ^ 2 ≤ (g W : ℝ) - U W - j * 1267650600228229401496703205376
  | 0, _hj, L, U, k, h => ⟨L, U, h, fun W _ => by simp⟩
  | j + 1, hj, L, U, k, h => by
    unfold pieces at h
    simp only [ivC_eq] at h
    have hp : (2:ℕ) ^ (m - 1) ≤ 16777216 := (Nat.pow_le_pow_right (by norm_num) (show m - 1 ≤ 24 by omega)).trans (by norm_num)
    obtain ⟨sl, sh, box, f, g, h, c⟩ := cellL_sound hp (fun W _ => wo_lt m _ W hm) (fun W _ => wo_lt m _ W hm) (fun W _ => wo_lt m _ W hm) h
    simp only [fc_eq, nadd, pk_add] at h
    obtain ⟨f', g', h, c'⟩ := pieces_sound hm hm' v w hn hξ j (by omega) _ _ k h
    refine ⟨f', g', h, fun W hW => ?_⟩
    obtain ⟨c1, c2, c3⟩ := c W hW
    obtain ⟨d1, d2, d3, d4⟩ := c' W hW
    obtain ⟨s0, s1⟩ := hξ W hW (Con t.k.b t.k.c) j (by omega)
    have a1 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.x w.x hn s0 s1
    have a2 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.y w.y hn s0 s1
    have a3 := mvs_sound (Con := Con) (leg := Con t.k.b t.k.c) v.z w.z hn s0 s1
    rw [← v.kx, ← v.ky] at a2
    rw [← v.kx, ← v.kz] at a3
    rw [← v.kx] at a1
    have q := cell_sound ((wo m t.k.a W : ℤ) - (2 ^ (m - 1) : ℕ)) ((wo m t.k.b W : ℤ) - (2 ^ (m - 1) : ℕ)) ((wo m t.k.c W : ℤ) - (2 ^ (m - 1) : ℕ)) (na := 0) (nb := 0) (nc := 0) box a1 a2 a3
    obtain ⟨-, q1, q2⟩ := q
    obtain ⟨e1, e2⟩ := c3 0 0 0
    have e1' : (f W : ℝ) - 1267650600228229401496703205376 ≤ _ := le_trans (by exact_mod_cast e1) q1
    have e2' : _ ≤ (g W : ℝ) - 1267650600228229401496703205376 := q2.trans (by exact_mod_cast e2)
    rw [v.kx] at e1' e2'
    have e1'' : (f W : ℝ) - 1267650600228229401496703205376 ≤ Ft Con X Y m ξ t W j * u ^ 2 := e1'
    have e2'' : Ft Con X Y m ξ t W j * u ^ 2 ≤ (g W : ℝ) - 1267650600228229401496703205376 := e2'
    rw [Finset.sum_range_succ, add_mul]
    push_cast at d3 d4 ⊢
    refine ⟨by omega, by omega, by linarith only [d3, e1''], by linarith only [d4, e2'']⟩

theorem pk_zero (l : List ℕ) : 0 = pk l fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pk_cons, ← ih]; rfl

theorem cor_sound {N : ℕ} (hm : 0 < m) (hm' : m ≤ 25) {t : Tm} {st : List Iv} (v : Val Con X Y t.k) (w : Now X Y t st) (hN : t.k.a < N ∧ t.k.b < N ∧ t.k.c < N) {n : ℕ} (hn : 0 < n)
    {ξ : ℕ → Bool → ℕ → ℝ} (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) {L U : ℕ → ℕ} {k : ℕ → ℕ → Bool}
    (h : cor (HB * ones l) (ones l) (2 ^ (m - 1)) ((List.range N).map fun v => col m v l) t st n (pk l L) (pk l U) k = true) :
      ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W ≤ L W + n * 2535301200456458802993406410752 ∧ g W ≤ U W + n * 2535301200456458802993406410752 ∧
        (f W : ℝ) - L W - n * 1267650600228229401496703205376 ≤ (∑ i ∈ Finset.range n, Ft Con X Y m ξ t W i) * u ^ 2 ∧
        (∑ i ∈ Finset.range n, Ft Con X Y m ξ t W i) * u ^ 2 ≤ (g W : ℝ) - U W - n * 1267650600228229401496703205376 := by
  have gd (i : ℕ) (hi : i < N) : ((List.range N).map fun v => col m v l).getD i 0 = pk l (wo m i) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [List.getElem_map, List.getElem_range]
    exact col_eq m i l
  unfold cor at h
  rw [gd _ hN.1, gd _ hN.2.1, gd _ hN.2.2] at h
  simp only [fc_eq, nadd, nmul] at h
  have e : 34359738368 * (pk l (wo m t.k.b) + pk l (wo m t.k.c)) + 2 ^ (m - 1) * 68719476736 * ones l + 4294967296 * pk l (wo m t.k.a)
      = pk l (dl (wo m t.k.a) (wo m t.k.b) (wo m t.k.c) (2 ^ (m - 1))) := by
    rw [pk_add, pk_mul, pk_one, pk_mul, pk_add, pk_add]; rfl
  rw [e] at h
  exact pieces_sound hm hm' v w hn hξ n le_rfl _ _ k h

/-- one end `e` of the interval of an edge -/
theorem endL_sound {jl ju : ℕ → ℕ} {b : ℕ} (hb : b ≤ 40564819207303340847894502572032) (hl : ∀ W ∈ l, jl W ≤ 81129638414606681695789005144064) (hu : ∀ W ∈ l, ju W ≤ 81129638414606681695789005144064)
    {e : ℤ} {k : ℕ → ℕ → Bool} (h : endL (ones l) b (pk l jl) (pk l ju) e k = true) :
    ∃ f g : ℕ → ℕ, k (pk l f) (pk l g) = true ∧ ∀ W ∈ l, f W < 2787593149816327892691964784081045188247552 ∧ g W < 2787593149816327892691964784081045188247552 ∧
      ∀ J : ℝ, (jl W : ℝ) - b ≤ J → J ≤ ju W - b → (f W : ℝ) - 1393796574908163946345982392040522594123776 ≤ J * e ∧ J * e ≤ (g W : ℝ) - 1393796574908163946345982392040522594123776 := by
  unfold endL at h
  cases e with
  | ofNat n =>
    simp only [nd_iff, fc_eq, nadd, nmul, nsub, pk_mul, pk_one, pk_add] at h
    obtain ⟨hn, h⟩ := h
    have hn := Nat.le_of_ble_eq_true hn
    refine ⟨_, _, h, fun W hW => ?_⟩
    have m1 : n * jl W ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn (hl W hW)
    have m2 : n * ju W ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn (hu W hW)
    have m3 : n * b ≤ 4294967296 * 40564819207303340847894502572032 := Nat.mul_le_mul hn hb
    have c : ((1393796574908163946345982392040522594123776 - n * b : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 - n * b := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    refine ⟨by omega, by omega, fun J j1 j2 => ?_⟩
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [Nat.cast_add, Nat.cast_add, c, Nat.cast_mul, Nat.cast_mul]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left j1 n0]
    · linarith only [mul_le_mul_of_nonneg_left j2 n0]
  | negSucc n =>
    simp only [nd_iff, fc_eq, nadd, nmul, nsub, pk_mul, pk_one] at h
    obtain ⟨hn, h⟩ := h
    have hn : n + 1 ≤ 4294967296 := by have := Nat.le_of_ble_eq_true hn; omega
    have m1 (W) (hW : W ∈ l) : (n + 1) * jl W ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn (hl W hW)
    have m2 (W) (hW : W ∈ l) : (n + 1) * ju W ≤ 4294967296 * 81129638414606681695789005144064 := Nat.mul_le_mul hn (hu W hW)
    have m3 : (n + 1) * b ≤ 4294967296 * 40564819207303340847894502572032 := Nat.mul_le_mul hn hb
    rw [pk_sub fun W hW => by have := m2 W hW; omega, pk_sub fun W hW => by have := m1 W hW; omega] at h
    refine ⟨_, _, h, fun W hW => ?_⟩
    have m1 := m1 W hW
    have m2 := m2 W hW
    refine ⟨by omega, by omega, fun J j1 j2 => ?_⟩
    have n0 : (0:ℝ) ≤ n + 1 := by positivity
    have c1 : ((1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * ju W : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * ju W := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have c2 : ((1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * jl W : ℕ) : ℝ) = 1393796574908163946345982392040522594123776 + (n + 1) * b - (n + 1) * jl W := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [c1, c2, Int.cast_negSucc]
    push_cast
    constructor
    · linarith only [mul_le_mul_of_nonneg_left j2 n0]
    · linarith only [mul_le_mul_of_nonneg_left j1 n0]

/-- the coefficient of an edge in the row `W`, times `u ^ 2` -/
def Je (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (m : ℕ) (ξ : ℕ → Bool → ℕ → ℝ) (n : ℕ) (e : Tm × Tm) (W : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, Ft Con X Y m ξ e.1 W i) * u ^ 2 + (∑ i ∈ Finset.range n, Ft Con X Y m ξ e.2 W i) * u ^ 2
/-- the product with the change of the edge, times `u ^ 3` -/
def Pe (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (m : ℕ) (ξ : ℕ → Bool → ℕ → ℝ) (n : ℕ) (e : Tm × Tm) (W : ℕ) : ℝ := Je Con X Y m ξ n e W * (del X Y e.1.k.b e.1.k.c * u)

/-- what an edge needs -/
structure EdOk (N : ℕ) (Con : ℕ → ℕ → Bool) (X Y : ℕ → V) (st : List Iv) (e : Tm × Tm) : Prop where
  v1 : Val Con X Y e.1.k
  v2 : Val Con X Y e.2.k
  w1 : Now X Y e.1 st
  w2 : Now X Y e.2 st
  n1 : e.1.k.a < N ∧ e.1.k.b < N ∧ e.1.k.c < N
  n2 : e.2.k.a < N ∧ e.2.k.b < N ∧ e.2.k.c < N

theorem mul_ends {J d a b lo hi : ℝ} (h1 : a ≤ d) (h2 : d ≤ b) (l1 : lo ≤ J * a) (l2 : lo ≤ J * b) (u1 : J * a ≤ hi) (u2 : J * b ≤ hi) : lo ≤ J * d ∧ J * d ≤ hi := by
  rcases le_total 0 J with j | j
  · exact ⟨l1.trans (mul_le_mul_of_nonneg_left h1 j), (mul_le_mul_of_nonneg_left h2 j).trans u2⟩
  · exact ⟨l2.trans (mul_le_mul_of_nonpos_left h2 j), (mul_le_mul_of_nonpos_left h1 j).trans u1⟩

theorem edges_sound {N : ℕ} (hm : 0 < m) (hm' : m ≤ 25) {st : List Iv} {n : ℕ} (hn : 0 < n) (hn' : n ≤ 16)
    {ξ : ℕ → Bool → ℕ → ℝ} (hξ : ∀ W ∈ l, ∀ leg, ∀ j < n, (j : ℝ) ≤ ξ W leg j * n ∧ ξ W leg j * n ≤ (j + 1 : ℕ)) :
    ∀ (es : List (Tm × Tm)) (_ : ∀ e ∈ es, EdOk N Con X Y st e) (L U : ℕ → ℕ) (k : List Rec → ℕ → ℕ → Bool),
      edges (HB * ones l) (ones l) (2 ^ (m - 1)) (2 * n * 1267650600228229401496703205376) ((List.range N).map fun v => col m v l) st n es (pk l L) (pk l U) k = true →
      ∃ (R : List Rec) (f g : ℕ → ℕ), k R (pk l f) (pk l g) = true ∧ R.length = es.length ∧
        (∀ W ∈ l, f W ≤ L W + es.length * 2787593149816327892691964784081045188247552 ∧ g W ≤ U W + es.length * 2787593149816327892691964784081045188247552 ∧
          (f W : ℝ) - L W - es.length * 1393796574908163946345982392040522594123776 ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
          (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - es.length * 1393796574908163946345982392040522594123776) ∧
        ∀ (i : ℕ) (h : i < es.length) (h' : i < R.length), ∃ jl ju pl pu : ℕ → ℕ, R[i] = ⟨pk l jl, pk l ju, pk l pl, pk l pu⟩ ∧
          ∀ W ∈ l, jl W < HB ∧ ju W < HB ∧ pl W < HB ∧ pu W < HB ∧
            (jl W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n es[i] W ∧ Je Con X Y m ξ n es[i] W ≤ (ju W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ∧
            (f W : ℝ) - L W - pl W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
            (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - U W - pu W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W
  | [], _, L, U, k, h => ⟨[], L, U, h, rfl, fun W _ => by simp, fun i h => by simp at h⟩
  | e :: es, ok, L, U, k, h => by
    have o := ok e List.mem_cons_self
    unfold edges at h
    rw [pk_zero l] at h
    obtain ⟨f1, g1, h, c1⟩ := cor_sound hm hm' o.v1 o.w1 o.n1 hn hξ h
    obtain ⟨f2, g2, h, c2⟩ := cor_sound hm hm' o.v2 o.w2 o.n2 hn hξ h
    rw [ivC_eq] at h
    have b0 : 2 * n * 1267650600228229401496703205376 ≤ 40564819207303340847894502572032 := by omega
    have b1 (W) (hW : W ∈ l) : f2 W ≤ 81129638414606681695789005144064 := by
      have := (c1 W hW).1; have := (c2 W hW).1; omega
    have b2 (W) (hW : W ∈ l) : g2 W ≤ 81129638414606681695789005144064 := by
      have := (c1 W hW).2.1; have := (c2 W hW).2.1; omega
    obtain ⟨x1, y1, h, d1⟩ := endL_sound b0 b1 b2 h
    obtain ⟨x2, y2, h, d2⟩ := endL_sound b0 b1 b2 h
    have big : 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    have big' : 81129638414606681695789005144064 < HB := by unfold HB; norm_num
    rw [mm_eq (fun W hW => (d1 W hW).1.trans big) fun W hW => (d2 W hW).1.trans big, mm_eq (fun W hW => (d1 W hW).2.1.trans big) fun W hW => (d2 W hW).2.1.trans big] at h
    simp only [fc_eq, nadd, pk_add] at h
    obtain ⟨R, f, g, h, len, s, r⟩ := edges_sound hm hm' hn hn' hξ es (fun e he => ok e (List.mem_cons_of_mem _ he)) _ _ _ h
    have J (W) (hW : W ∈ l) : (f2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n e W ∧ Je Con X Y m ξ n e W ≤ (g2 W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) := by
      obtain ⟨-, -, a1, a2⟩ := c1 W hW
      obtain ⟨-, -, a3, a4⟩ := c2 W hW
      unfold Je
      push_cast at a1 a2 ⊢
      constructor
      · linarith only [a1, a3]
      · linarith only [a2, a4]
    have P (W) (hW : W ∈ l) : ((min (x1 W) (x2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 ≤ Pe Con X Y m ξ n e W ∧
        Pe Con X Y m ξ n e W ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) - 1393796574908163946345982392040522594123776 := by
      obtain ⟨j1, j2⟩ := J W hW
      obtain ⟨p1, p2⟩ := (d1 W hW).2.2 _ j1 j2
      obtain ⟨p3, p4⟩ := (d2 W hW).2.2 _ j1 j2
      have m1 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x1 W := by exact_mod_cast min_le_left _ _
      have m2 : ((min (x1 W) (x2 W) : ℕ) : ℝ) ≤ x2 W := by exact_mod_cast min_le_right _ _
      have m3 : (y1 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have m4 : (y2 W : ℝ) ≤ ((max (y1 W) (y2 W) : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
      exact mul_ends o.w1.x.1 o.w1.x.2 (by linarith only [m1, p1]) (by linarith only [m2, p3]) (by linarith only [m3, p2]) (by linarith only [m4, p4])
    refine ⟨_, f, g, h, by simp [len], fun W hW => ?_, fun i hi hi' => ?_⟩
    · obtain ⟨s1, s2, s3, s4⟩ := s W hW
      obtain ⟨p1, p2⟩ := P W hW
      have := (d1 W hW).1
      have := (d1 W hW).2.1
      have := (d2 W hW).2.1
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.cast_add] at s3 s4
      push_cast at s3 s4 p1 p2 ⊢
      refine ⟨by omega, by omega, by linarith only [s3, p1], by linarith only [s4, p2]⟩
    · cases i with
      | zero =>
        refine ⟨f2, g2, _, _, rfl, fun W hW => ?_⟩
        obtain ⟨-, -, s3, s4⟩ := s W hW
        obtain ⟨p1, p2⟩ := P W hW
        obtain ⟨j1, j2⟩ := J W hW
        refine ⟨(b1 W hW).trans_lt big', (b2 W hW).trans_lt big', (min_le_left _ _).trans_lt ((d1 W hW).1.trans big), max_lt ((d1 W hW).2.1.trans big) ((d2 W hW).2.1.trans big), j1, j2, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s3
          push_cast at s3 ⊢
          linarith only [s3]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_zero]
          rw [Nat.cast_add] at s4
          push_cast at s4 ⊢
          linarith only [s4]
      | succ i =>
        obtain ⟨jl, ju, pl, pu, e1, q⟩ := r i (by simpa using hi) (by simpa using hi')
        refine ⟨jl, ju, pl, pu, by simpa using e1, fun W hW => ?_⟩
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := q W hW
        obtain ⟨p1, p2⟩ := P W hW
        refine ⟨q1, q2, q3, q4, by simpa using q5, by simpa using q6, ?_, ?_⟩
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q7
          push_cast at q7 p1 ⊢
          linarith only [q7, p1]
        · simp only [List.length_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
          rw [Nat.cast_add] at q8
          push_cast at q8 p2 ⊢
          linarith only [q8, p2]

/-- the row excludes the values between the new and the old end -/
theorem up_arith {j x lo hi : ℝ} {jl ju a b : ℤ} {L U : ℤ} (h1 : (jl : ℝ) ≤ j) (h2 : j ≤ ju) (x1 : (a : ℝ) ≤ x) (x2 : x ≤ b) (l : lo + j * x ≤ 0) (r : 0 ≤ hi + j * x)
    (hl : (L : ℝ) ≤ lo) (hr : hi ≤ U) : ¬ (0 < (imul ⟨jl, ju⟩ ⟨a, b⟩).lo + L ∨ (imul ⟨jl, ju⟩ ⟨a, b⟩).hi + U < 0) := by
  have q := imul_sound (a := ⟨jl, ju⟩) (b := ⟨a, b⟩) ⟨h1, h2⟩ ⟨x1, x2⟩
  rintro (h | h)
  · have : (0:ℝ) < (imul ⟨jl, ju⟩ ⟨a, b⟩).lo + L := by exact_mod_cast h
    linarith only [this, q.1, l, hl]
  · have : ((imul ⟨jl, ju⟩ ⟨a, b⟩).hi : ℝ) + U < 0 := by exact_mod_cast h
    linarith only [this, q.2, r, hr]

/-- what an update says about the change `x` (times `u`) of its edge -/
def Up.Says (p : Up) (x : ℝ) : Prop := match p.s with | true => x ≤ p.v | false => (p.v : ℝ) ≤ x

theorem upOk_sound {n : ℕ} {ξ : ℕ → Bool → ℕ → ℝ} {es : List (Tm × Tm)} {st : List Iv} {R : List Rec} {f g : ℕ → ℕ} (len : R.length = es.length)
    (hf : ∀ W ∈ l, f W < HB ∧ g W < HB)
    (r : ∀ (i : ℕ) (h : i < es.length) (h' : i < R.length), ∃ jl ju pl pu : ℕ → ℕ, R[i] = ⟨pk l jl, pk l ju, pk l pl, pk l pu⟩ ∧
          ∀ W ∈ l, jl W < HB ∧ ju W < HB ∧ pl W < HB ∧ pu W < HB ∧
            (jl W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ≤ Je Con X Y m ξ n es[i] W ∧ Je Con X Y m ξ n es[i] W ≤ (ju W : ℝ) - (2 * n * 1267650600228229401496703205376 : ℕ) ∧
            (f W : ℝ) - (0:ℕ) - pl W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W ≤ (es.map fun e => Pe Con X Y m ξ n e W).sum ∧
            (es.map fun e => Pe Con X Y m ξ n e W).sum ≤ (g W : ℝ) - (0:ℕ) - pu W - (es.length - 1) * 1393796574908163946345982392040522594123776 + Pe Con X Y m ξ n es[i] W)
    (zero : ∀ W ∈ l, (es.map fun e => Pe Con X Y m ξ n e W).sum = 0) {p : Up} (hi : p.i < es.length)
    (now : In (st.getD p.i ⟨0, 0⟩) (del X Y es[p.i].1.k.b es[p.i].1.k.c))
    (ok : upOk R (pk l f) (pk l g) (2 * n * 1267650600228229401496703205376) (1393796574908163946345982392040522594123776 * (es.length - 1)) st l.length p = true) :
    p.Says (del X Y es[p.i].1.k.b es[p.i].1.k.c * u) := by
  have hi' : p.i < R.length := by omega
  obtain ⟨jl, ju, pl, pu, e, q⟩ := r p.i hi hi'
  unfold upOk at ok
  rw [nd_iff] at ok
  obtain ⟨hr, ok⟩ := ok
  rw [Nat.blt_eq] at hr
  rw [List.getD_eq_getElem _ _ hi', e] at ok
  simp only [fcI_eq] at ok
  have HBB : HB < B := by rw [B_two]; have := HB_pos; omega
  have hW := List.getElem_mem hr
  rw [gt_eq (fun W hW => (hf W hW).1.trans HBB) hr, gt_eq (fun W hW => (hf W hW).2.trans HBB) hr, gt_eq (fun W hW => (q W hW).1.trans HBB) hr,
    gt_eq (fun W hW => (q W hW).2.1.trans HBB) hr, gt_eq (fun W hW => (q W hW).2.2.1.trans HBB) hr, gt_eq (fun W hW => (q W hW).2.2.2.1.trans HBB) hr] at ok
  obtain ⟨-, -, -, -, q5, q6, q7, q8⟩ := q _ hW
  have z := zero _ hW
  have pe : Pe Con X Y m ξ n es[p.i] l[p.r] = Je Con X Y m ξ n es[p.i] l[p.r] * (del X Y es[p.i].1.k.b es[p.i].1.k.c * u) := rfl
  rw [z, pe] at q7 q8
  have n1 := now.1
  have n2 := now.2
  clear r z zero pe now hW hf e q
  generalize l[p.r] = W at *
  generalize es[p.i] = ee at *
  simp only [nadd] at ok
  have el : ((1393796574908163946345982392040522594123776 * (es.length - 1) : ℕ) : ℝ) = (es.length - 1) * 1393796574908163946345982392040522594123776 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  generalize 1393796574908163946345982392040522594123776 * (es.length - 1) = c at *
  generalize 2 * n * 1267650600228229401496703205376 = b at *
  generalize del X Y ee.1.k.b ee.1.k.c * u = x at *
  have i1 (a b : ℕ) : ((Int.sub (Int.ofNat a) (Int.ofNat b) : ℤ) : ℝ) = (a : ℝ) - b := by
    show ((((a : ℤ) - (b : ℤ) : ℤ)) : ℝ) = _; push_cast; ring
  have q7' : (f W : ℝ) - pl W - c + Je Con X Y m ξ n ee W * x ≤ 0 := by rw [el]; push_cast at q7; linarith only [q7]
  have q8' : 0 ≤ (g W : ℝ) - pu W - c + Je Con X Y m ξ n ee W * x := by rw [el]; push_cast at q8; linarith only [q8]
  have fin (a d : ℤ) (h1 : (a : ℝ) ≤ x) (h2 : x ≤ d) := up_arith (L := Int.sub (Int.ofNat (f W)) (Int.ofNat (pl W + c))) (U := Int.sub (Int.ofNat (g W)) (Int.ofNat (pu W + c)))
    (jl := Int.sub (Int.ofNat (jl W)) (Int.ofNat b)) (ju := Int.sub (Int.ofNat (ju W)) (Int.ofNat b))
    (by rw [i1]; exact q5) (by rw [i1]; exact q6) h1 h2 q7' q8' (by rw [i1]; push_cast; linarith only) (by rw [i1]; push_cast; linarith only)
  rw [Bool.or_eq_true, lt_iff, lt_iff] at ok
  unfold Up.Says
  cases hs : p.s with
  | true =>
    simp only [hs] at ok ⊢
    by_contra! h
    exact fin _ _ h.le n2 ok
  | false =>
    simp only [hs] at ok ⊢
    by_contra! h
    exact fin _ _ n1 h.le ok

theorem upd_sound {E : List (ℕ × ℕ)} : ∀ (ups : List Up) {st : List Iv}, Rt X Y E st →
    (∀ p ∈ ups, p.i < E.length → p.Says (del X Y (E.getD p.i (0, 0)).1 (E.getD p.i (0, 0)).2 * u)) → Rt X Y E (ups.foldl upd st)
  | [], _, r, _ => r
  | p :: ups, st, r, h => by
    rw [List.foldl_cons]
    refine upd_sound ups ?_ fun q hq => h q (List.mem_cons_of_mem _ hq)
    have := h p List.mem_cons_self
    unfold upd
    unfold Up.Says at this
    cases hs : p.s with
    | true => simp only [hs] at this ⊢; exact r.setHi this
    | false => simp only [hs] at this ⊢; exact r.setLo this

theorem stC_eq : ∀ (st : List Iv) (k : List Iv → Bool), stC st k = k st
  | [], _ => rfl
  | d :: st, k => by unfold stC; rw [ivC_eq, stC_eq st]

theorem colsC_eq (m : ℕ) (rows : List ℕ) : ∀ (vs : List ℕ) (k : List ℕ → Bool), colsC m rows vs k = k (vs.map fun v => col m v rows)
  | [], _ => rfl
  | v :: vs, k => by unfold colsC; rw [fc_eq, colsC_eq m rows vs]; rfl

/-- **One pass.** -/
theorem Pass.sound {N : ℕ} {E : List (ℕ × ℕ)} {es : List (Tm × Tm)} (idx : es.map (fun e => e.1.ix) = List.range E.length)
    (ok : ∀ e ∈ es, (e.1.At E ∧ e.2.At E) ∧ (Val Con X Y e.1.k ∧ Val Con X Y e.2.k) ∧ (e.1.k.a < N ∧ e.1.k.b < N ∧ e.1.k.c < N) ∧ (e.2.k.a < N ∧ e.2.k.b < N ∧ e.2.k.c < N))
    (rel : ∀ (w : ℕ → ℝ) (n : ℕ), 0 < n → ∃ ξ : Bool → ℕ → ℝ, (∀ leg, ∀ j < n, (j : ℝ) ≤ ξ leg j * n ∧ ξ leg j * n ≤ (j + 1 : ℕ) ∧ 0 ≤ ξ leg j ∧ ξ leg j ≤ 1) ∧
      (es.map fun e => (∑ j ∈ Finset.range n, (Fg w (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg w (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c).sum = 0)
    {p : Pass} {st : List Iv} {k : List Iv → Bool} (r : Rt X Y E st) (h : p.run N m es st k = true) : ∃ st', k st' = true ∧ Rt X Y E st' := by
  unfold Pass.run at h
  simp only [nd_iff] at h
  obtain ⟨n0, n1, m0, m1, el, h⟩ := h
  have n0 := (Nat.blt_eq).mp n0
  have n1 := Nat.le_of_ble_eq_true n1
  have m0 := (Nat.blt_eq).mp m0
  have m1 := Nat.le_of_ble_eq_true m1
  have el := Nat.le_of_ble_eq_true el
  rw [fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq] at h
  rw [show Nat.mul HB (ones p.rows) = HB * ones p.rows from rfl, show Nat.pow 2 (Nat.sub m 1) = 2 ^ (m - 1) from rfl, nmul, nmul] at h
  choose ξ hξ zero using fun W : ℕ => rel (wr m W) p.n n0
  have good : ∀ e ∈ es, EdOk N Con X Y st e := fun e he => by
    obtain ⟨⟨a1, a2⟩, ⟨v1, v2⟩, n1, n2⟩ := ok e he
    exact ⟨v1, v2, a1.now r, a2.now r, n1, n2⟩
  rw [pk_zero p.rows] at h
  obtain ⟨R, f, g, h, len, s, rr⟩ := edges_sound m0 m1 n0 n1 (ξ := ξ) (fun W _ leg j hj => ⟨(hξ W leg j hj).1, (hξ W leg j hj).2.1⟩) es good _ _ _ h
  rw [fc_eq, nd_iff, stC_eq, nmul, nsub] at h
  obtain ⟨ups, h⟩ := h
  refine ⟨_, h, upd_sound p.ups r fun q hq hi => ?_⟩
  have le : es.length = E.length := by simpa using congrArg List.length idx
  have i0 : q.i < es.length := by omega
  have ix : es[q.i].1.ix = q.i := by
    have := congrArg (fun l => l[q.i]?) idx
    simpa [i0, hi] using this
  have mem := List.getElem_mem i0
  have now := (good _ mem).w1.x
  rw [ix] at now
  have z : ∀ W ∈ p.rows, (es.map fun e => Pe Con X Y m ξ p.n e W).sum = 0 := fun W _ => by
    have e : (es.map fun e => Pe Con X Y m ξ p.n e W) = es.map fun e => u ^ 3 * ((∑ j ∈ Finset.range p.n, (Fg (wr m W) (pth Con X Y (Con e.1.k.b e.1.k.c) (ξ W (Con e.1.k.b e.1.k.c) j)) (tri e.1.k)
        + Fg (wr m W) (pth Con X Y (Con e.2.k.b e.2.k.c) (ξ W (Con e.2.k.b e.2.k.c) j)) (tri e.2.k))) * del X Y e.1.k.b e.1.k.c) := by
      refine List.map_congr_left fun e _ => ?_
      unfold Pe Je Ft
      rw [Finset.sum_add_distrib]
      ring
    rw [e, List.sum_map_mul_left, zero W, mul_zero]
  have bd : ∀ W ∈ p.rows, f W < HB ∧ g W < HB := fun W hW => by
    obtain ⟨a, b, -, -⟩ := s W hW
    have : es.length * 2787593149816327892691964784081045188247552 ≤ 256 * 2787593149816327892691964784081045188247552 := Nat.mul_le_mul_right _ el
    have hb : 256 * 2787593149816327892691964784081045188247552 < HB := by unfold HB; norm_num
    omega
  have told := upOk_sound len bd rr z i0 now ((all_iff.mp ups) q hq)
  have e := del_has (X := X) (Y := Y) (ok _ mem).1.1.x.2
  rw [ix] at e
  rw [e]
  exact told
end real

/-- **All passes of a frame.** -/
theorem _root_.Tammes.Loc.K.Frame.goes_pass (F : Frame) (ok : F.ok = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.pass start l fin = true) : F.Goes start fin := by
  intro X Y hX hT hY E hE M hM s hs n2 r
  simp only [Frame.pass, Bool.and_eq_true] at g
  obtain ⟨Con, idx, h, rel⟩ := F.core ok hX hT hY hE hM hs n2 (subs_sound g.1 r)
  have go : ∀ (l : List Pass) (st : List Iv), runs F.N F.m F.es fin l st = true → Rt (ex X) (ex Y) F.E st → ∃ st, fin st = true ∧ Rt (ex X) (ex Y) F.E st := by
    intro l
    induction l with
    | nil => intro st h r; exact ⟨st, h, r⟩
    | cons p l ih =>
      intro st q r
      obtain ⟨st', a, b⟩ := Pass.sound idx h rel r q
      exact ih st' a b
  exact go l start g.2 r

end Tammes.Loc.K.Ps

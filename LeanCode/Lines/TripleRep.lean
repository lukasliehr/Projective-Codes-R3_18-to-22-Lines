import Lines.TripleK
import Mathlib.Tactic
import Mathlib.Analysis.RCLike.Basic

/-! # Three-point bound for lines: the values of the check are polynomials

`ev x y z p`: the value of a list of terms. `Rep w M N m v f`: there is a list of terms with the value `v` at `2 ^ w, 2 ^ (w M), 2 ^ (w M ^ 2)` and the values `f` at real points, whose coefficients
have the absolute sum at most `N` and whose exponents are at most `m`. `coefs`: the coefficients are the digits of `v`. -/

noncomputable section
open Finset
namespace Lines.TriK
open Tammes.FaceK (force forceI and2)

theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := by cases e <;> rfl
theorem forceI_eq {α : Type} (e : ℤ) (f : ℤ → α) : forceI e f = f e := by
  cases e with
  | ofNat n => exact force_eq n fun n => f (Int.ofNat n)
  | negSucc n => exact force_eq n fun n => f (Int.negSucc n)
theorem and2_iff {a b : Bool} : and2 a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [and2]

/-! ### Lists of terms -/
section
variable {R : Type} [CommRing R] (x y z : R)
def ev : Poly → R
  | [] => 0
  | t :: p => (t.c : R) * (x ^ t.a * (y ^ t.b * z ^ t.e)) + ev p
def scale (t : Tm) (p : Poly) : Poly := p.map fun s => ⟨t.c * s.c, t.a + s.a, t.b + s.b, t.e + s.e⟩
def mul : Poly → Poly → Poly
  | [], _ => []
  | t :: p, q => scale t q ++ mul p q

theorem ev_append (p q : Poly) : ev x y z (p ++ q) = ev x y z p + ev x y z q := by
  induction p with
  | nil => simp [ev]
  | cons t p ih => rw [List.cons_append, ev, ih, ev]; ring
theorem ev_scale (t : Tm) (p : Poly) : ev x y z (scale t p) = (t.c : R) * (x ^ t.a * (y ^ t.b * z ^ t.e)) * ev x y z p := by
  induction p with
  | nil => simp [scale, ev]
  | cons s p ih =>
    have : scale t (s :: p) = ⟨t.c * s.c, t.a + s.a, t.b + s.b, t.e + s.e⟩ :: scale t p := rfl
    rw [this, ev, ih, ev]; push_cast; ring
theorem ev_mul (p q : Poly) : ev x y z (mul p q) = ev x y z p * ev x y z q := by
  induction p with
  | nil => simp [mul, ev]
  | cons t p ih => rw [mul, ev_append, ev_scale, ih, ev]; ring
end

theorem nrmP_append (p q : Poly) : nrmP (p ++ q) = nrmP p + nrmP q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons t p ih => show t.c.natAbs + nrmP (p ++ q) = t.c.natAbs + nrmP p + nrmP q; rw [ih]; omega
theorem nrmP_scale (t : Tm) (p : Poly) : nrmP (scale t p) = t.c.natAbs * nrmP p := by
  induction p with
  | nil => rfl
  | cons s p ih => show (t.c * s.c).natAbs + nrmP (scale t p) = t.c.natAbs * (s.c.natAbs + nrmP p); rw [ih, Int.natAbs_mul]; ring
theorem nrmP_mul (p q : Poly) : nrmP (mul p q) = nrmP p * nrmP q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons t p ih => rw [mul, nrmP_append, nrmP_scale, ih]; show _ = (t.c.natAbs + nrmP p) * nrmP q; ring

def Dg (m : ℕ) (p : Poly) : Prop := ∀ t ∈ p, t.a ≤ m ∧ t.b ≤ m ∧ t.e ≤ m
theorem Dg.append {m : ℕ} {p q : Poly} (a : Dg m p) (b : Dg m q) : Dg m (p ++ q) := fun t h => (List.mem_append.mp h).elim (a t) (b t)
theorem Dg.mul {m n : ℕ} : ∀ {p q : Poly}, Dg m p → Dg n q → Dg (m + n) (mul p q)
  | [], _, _, _ => fun _ h => absurd h (by simp [TriK.mul])
  | t :: p, q, a, b => by
    refine Dg.append (fun s h => ?_) (Dg.mul (fun s h => a s (List.mem_cons_of_mem _ h)) b)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    have := a t List.mem_cons_self; have := b r hr
    dsimp only; omega

/-! ### Values with a list of terms -/
variable {w M : ℕ}
def Rep (w M N m : ℕ) (v : ℤ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ p : Poly, ev (2 ^ w) (2 ^ (w * M)) (2 ^ (w * (M * M))) p = v ∧ (∀ x y z, ev x y z p = f x y z) ∧ nrmP p ≤ N ∧ Dg m p

variable {N N' m m' : ℕ} {v v' : ℤ} {f f' : ℝ → ℝ → ℝ → ℝ}
theorem Rep.add (a : Rep w M N m v f) (b : Rep w M N' m v' f') : Rep w M (N + N') m (v + v') fun x y z => f x y z + f' x y z := by
  obtain ⟨p, a1, a2, a3, a4⟩ := a; obtain ⟨q, b1, b2, b3, b4⟩ := b
  exact ⟨p ++ q, by rw [ev_append, a1, b1], fun x y z => by rw [ev_append, a2, b2], by rw [nrmP_append]; omega, a4.append b4⟩
theorem Rep.mul (a : Rep w M N m v f) (b : Rep w M N' m' v' f') : Rep w M (N * N') (m + m') (v * v') fun x y z => f x y z * f' x y z := by
  obtain ⟨p, a1, a2, a3, a4⟩ := a; obtain ⟨q, b1, b2, b3, b4⟩ := b
  exact ⟨TriK.mul p q, by rw [ev_mul, a1, b1], fun x y z => by rw [ev_mul, a2, b2], by rw [nrmP_mul]; exact Nat.mul_le_mul a3 b3, a4.mul b4⟩
theorem Rep.mono (a : Rep w M N m v f) (h : N ≤ N') (k : m ≤ m') : Rep w M N' m' v f := by
  obtain ⟨p, a1, a2, a3, a4⟩ := a
  exact ⟨p, a1, a2, a3.trans h, fun t ht => by have := a4 t ht; omega⟩
theorem Rep.congr (a : Rep w M N m v f) (h : ∀ x y z, f x y z = f' x y z) (e : v = v') : Rep w M N m v' f' := by
  obtain ⟨p, a1, a2, a3, a4⟩ := a
  exact ⟨p, a1.trans e, fun x y z => (a2 x y z).trans (h x y z), a3, a4⟩
theorem Rep.term (t : Tm) (h : t.a ≤ m ∧ t.b ≤ m ∧ t.e ≤ m) : Rep w M t.c.natAbs m (tmK w M t) fun x y z => t.c * (x ^ t.a * (y ^ t.b * z ^ t.e)) := by
  refine ⟨[t], ?_, fun x y z => by simp [ev], le_of_eq (Nat.add_zero _), fun s hs => by rw [List.mem_singleton.mp hs]; exact h⟩
  have : tmK w M t = t.c * (2 : ℤ) ^ (w * (t.a + M * (t.b + M * t.e))) := by
    show t.c * ((2 ^ (w * (t.a + M * (t.b + M * t.e))) : ℕ) : ℤ) = _; push_cast; rfl
  rw [this, ev, ev, add_zero, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 2; ring
theorem Rep.const (c : ℤ) : Rep w M c.natAbs m c fun _ _ _ => c :=
  (Rep.term ⟨c, 0, 0, 0⟩ (by simp)).congr (fun x y z => by simp) (by show c * ((2 ^ (w * (0 + M * (0 + M * 0))) : ℕ) : ℤ) = c; simp)
theorem Rep.zero : Rep w M 0 m 0 fun _ _ _ => 0 := (Rep.const 0).congr (fun _ _ _ => by simp) rfl
theorem Rep.neg (a : Rep w M N m v f) : Rep w M N m (-v) fun x y z => -f x y z :=
  (((Rep.const (m := 0) (-1)).mul a).mono (by simp) (by simp)).congr (fun x y z => by push_cast; ring) (by ring)
theorem Rep.sub (a : Rep w M N m v f) (b : Rep w M N' m v' f') : Rep w M (N + N') m (v - v') fun x y z => f x y z - f' x y z :=
  (a.add b.neg).congr (fun x y z => by ring) (by ring)
theorem Rep.x : Rep w M 1 1 (pw w) fun x _ _ => x :=
  (Rep.term ⟨1, 1, 0, 0⟩ (by simp)).congr (fun x y z => by simp) (by show 1 * ((2 ^ (w * (1 + M * (0 + M * 0))) : ℕ) : ℤ) = ((2 ^ w : ℕ) : ℤ); simp)
theorem Rep.y : Rep w M 1 1 (pw (w * M)) fun _ y _ => y :=
  (Rep.term ⟨1, 0, 1, 0⟩ (by simp)).congr (fun x y z => by simp) (by show 1 * ((2 ^ (w * (0 + M * (1 + M * 0))) : ℕ) : ℤ) = ((2 ^ (w * M) : ℕ) : ℤ); simp)
theorem Rep.z : Rep w M 1 1 (pw (w * (M * M))) fun _ _ z => z :=
  (Rep.term ⟨1, 0, 0, 1⟩ (by simp)).congr (fun x y z => by simp) (by show 1 * ((2 ^ (w * (0 + M * (0 + M * 1))) : ℕ) : ℤ) = ((2 ^ (w * (M * M)) : ℕ) : ℤ); simp)
theorem Rep.pow (a : Rep w M N m v f) : ∀ n, Rep w M (N ^ n) (n * m) (powK v n) fun x y z => f x y z ^ n
  | 0 => (Rep.const 1).congr (fun _ _ _ => by simp) rfl
  | n + 1 => ((Rep.pow a n).mul a).mono (by rw [pow_succ]) (by rw [Nat.succ_mul]) |>.congr (fun _ _ _ => by rw [pow_succ]) rfl

/-! ### The polynomials of the check -/
/-- `p₀ x ^ k + p₁ x ^ (k + 2) + …` -/
def uni (x : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | k, c :: cs => c * x ^ k + uni x (k + 2) cs
theorem Rep.uniX (m : ℕ) : ∀ (cs : List ℤ) (k : ℕ), k + 2 * cs.length ≤ m + 2 → Rep w M (absL cs) m (uniK w k cs) fun x _ _ => uni x k cs
  | [], _, _ => Rep.zero
  | c :: cs, k, h => by
    rw [List.length_cons] at h
    refine ((Rep.term ⟨c, k, 0, 0⟩ (by simp; omega)).add (Rep.uniX m cs (k + 2) (by omega))).congr (fun x y z => by simp [uni]) ?_
    show c * ((2 ^ (w * (k + M * (0 + M * 0))) : ℕ) : ℤ) + _ = c * ((2 ^ (w * k) : ℕ) : ℤ) + _
    simp
theorem Rep.uniY (m : ℕ) : ∀ (cs : List ℤ) (k : ℕ), k + 2 * cs.length ≤ m + 2 → Rep w M (absL cs) m (uniK (w * M) k cs) fun _ y _ => uni y k cs
  | [], _, _ => Rep.zero
  | c :: cs, k, h => by
    rw [List.length_cons] at h
    refine ((Rep.term ⟨c, 0, k, 0⟩ (by simp; omega)).add (Rep.uniY m cs (k + 2) (by omega))).congr (fun x y z => by simp [uni]) ?_
    show c * ((2 ^ (w * (0 + M * (k + M * 0))) : ℕ) : ℤ) + _ = c * ((2 ^ (w * M * k) : ℕ) : ℤ) + _
    simp [mul_assoc]

def qh (a b : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, q0, _ => q0
  | n + 1, q0, q1 => qh a b n q1 (2 * (a * q1) - b * q0)
theorem Rep.qh {fa fb : ℝ → ℝ → ℝ → ℝ} {a b : ℤ} (A : Rep w M 2 1 a fa) (B : Rep w M 4 2 b fb) : ∀ (n k : ℕ) {n0 n1 : ℕ} {q0 q1 : ℤ} {f0 f1 : ℝ → ℝ → ℝ → ℝ}, Rep w M n0 k q0 f0 →
    Rep w M n1 (k + 1) q1 f1 → Rep w M (nqh n n0 n1) (k + n) (qhK a b n q0 q1) fun x y z => TriK.qh (fa x y z) (fb x y z) n (f0 x y z) (f1 x y z)
  | 0, _, _, _, _, _, _, _, h0, _ => h0
  | n + 1, k, n0, n1, q0, q1, f0, f1, h0, h1 => by
    have s := Rep.qh A B n (k + 1) h1 ((((Rep.const (m := 0) 2).mul (A.mul h1)).mono (N' := 2 * (2 * n1)) (m' := k + 1 + 1) le_rfl (by omega)).sub ((B.mul h0).mono (N' := 4 * n0) (m' := k + 1 + 1) le_rfl (by omega)))
    have e1 : nqh (n + 1) n0 n1 = nqh n n1 (2 * (2 * n1) + 4 * n0) := force_eq _ _
    have e2 : qhK a b (n + 1) q0 q1 = qhK a b n q1 (2 * (a * q1) - b * q0) := forceI_eq _ _
    rw [e1, e2, show k + (n + 1) = k + 1 + n by omega]
    exact s.congr (fun x y z => by simp [TriK.qh]) rfl

/-- the function of the pair `(h, cs)` -/
def Ef (m h : ℕ) (cs : List ℤ) (x y z : ℝ) : ℝ :=
  uni x (h % 2) cs * uni x (h % 2) cs * (1 - x * x) ^ h + m * (uni x (h % 2) cs * uni y (h % 2) cs * qh (z - x * y) ((1 - x * x) * (1 - y * y)) h 1 (z - x * y))
theorem Rep.E {d : ℕ} (n h : ℕ) (cs : List ℤ) (hd : h + (h % 2 + 2 * cs.length) ≤ d + 2) (hh : h ≤ d) : Rep w M (nE n h cs) (2 * d) (EK n w M h cs) (Ef n h cs) := by
  have p := Rep.uniX (w := w) (M := M) (d - h) cs (h % 2) (by omega)
  have q := Rep.uniY (w := w) (M := M) (d - h) cs (h % 2) (by omega)
  have a : Rep w M 2 1 (pw (w * (M * M)) - pw w * pw (w * M)) fun x y z => z - x * y := by
    obtain ⟨p, a1, a2, a3, a4⟩ := Rep.x (w := w) (M := M)
    refine ⟨[⟨1, 0, 0, 1⟩, ⟨-1, 1, 1, 0⟩], ?_, fun x y z => by simp [ev]; ring, by decide, by intro t ht; simp at ht; rcases ht with rfl | rfl <;> simp⟩
    show _ = ((2 ^ (w * (M * M)) : ℕ) : ℤ) - ((2 ^ w : ℕ) : ℤ) * ((2 ^ (w * M) : ℕ) : ℤ)
    simp [ev]; ring
  have e : Rep w M 2 2 (1 - pw w * pw w) fun x _ _ => 1 - x * x := ((Rep.const 1).sub (Rep.x.mul Rep.x)).congr (fun _ _ _ => by simp) rfl
  have e' : Rep w M 2 2 (1 - pw (w * M) * pw (w * M)) fun _ y _ => 1 - y * y := ((Rep.const 1).sub (Rep.y.mul Rep.y)).congr (fun _ _ _ => by simp) rfl
  have b : Rep w M 4 2 ((1 - pw w * pw w) * (1 - pw (w * M) * pw (w * M))) fun x y _ => (1 - x * x) * (1 - y * y) := by
    refine ⟨[⟨1, 0, 0, 0⟩, ⟨-1, 2, 0, 0⟩, ⟨-1, 0, 2, 0⟩, ⟨1, 2, 2, 0⟩], ?_, fun x y z => by simp [ev]; ring, by decide, by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl <;> simp⟩
    show _ = (1 - ((2 ^ w : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ)) * (1 - ((2 ^ (w * M) : ℕ) : ℤ) * ((2 ^ (w * M) : ℕ) : ℤ))
    simp [ev]; ring
  have t := Rep.qh a b h 0 (Rep.const 1) a
  have s := ((((p.mul p).mul (e.pow h)).mono (m' := 2 * d) le_rfl (by omega)).add (((Rep.const (m := 0) (n : ℤ)).mul ((p.mul q).mul t)).mono (m' := 2 * d) le_rfl (by omega)))
  have e1 : nE n h cs = absL cs * absL cs * 2 ^ h + n * (absL cs * absL cs * nqh h 1 2) := force_eq _ _
  have e2 : EK n w M h cs = uniK w (h % 2) cs * uniK w (h % 2) cs * powK (1 - pw w * pw w) h +
      n * (uniK w (h % 2) cs * uniK (w * M) (h % 2) cs * qhK (pw (w * (M * M)) - pw w * pw (w * M)) ((1 - pw w * pw w) * (1 - pw (w * M) * pw (w * M))) h 1 (pw (w * (M * M)) - pw w * pw (w * M))) := by
    unfold EK; simp only [forceI_eq]; rfl
  rw [e1, e2]
  exact s.congr (fun x y z => by simp [Ef]) rfl

/-- the multipliers -/
def Gf (A B g : ℕ) (x y z : ℝ) : ℝ := match g with | 0 => 1 | 1 => A - B * (x * x) | _ => 1 + 2 * (x * (y * z)) - x * x - y * y - z * z
theorem Rep.G (A B g : ℕ) : Rep w M (ng A B g) (if g = 0 then 0 else 2) (gK A B w M g) (Gf A B g) := by
  match g with
  | 0 => exact (Rep.const 1).congr (fun _ _ _ => by simp [Gf]) rfl
  | 1 =>
    refine (((Rep.const (m := 2) (A : ℤ)).sub (((Rep.const (m := 0) (B : ℤ)).mul (Rep.x.mul Rep.x)).mono (m' := 2) le_rfl (by omega))).mono (N' := A + B) (m' := 2) (by simp) le_rfl).congr (fun _ _ _ => by simp [Gf]) rfl
  | g + 2 =>
    refine ⟨[⟨1, 0, 0, 0⟩, ⟨2, 1, 1, 1⟩, ⟨-1, 2, 0, 0⟩, ⟨-1, 0, 2, 0⟩, ⟨-1, 0, 0, 2⟩], ?_, fun x y z => by simp [ev, Gf]; ring, by show _ ≤ 6; decide,
      by intro t ht; simp at ht; rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp⟩
    have : gK A B w M (g + 2) = 1 + 2 * (pw w * (pw (w * M) * pw (w * (M * M)))) - pw w * pw w - pw (w * M) * pw (w * M) - pw (w * (M * M)) * pw (w * (M * M)) := by
      simp only [gK, forceI_eq]; rfl
    rw [this]
    show _ = 1 + 2 * (((2 ^ w : ℕ) : ℤ) * (((2 ^ (w * M) : ℕ) : ℤ) * ((2 ^ (w * (M * M)) : ℕ) : ℤ))) - ((2 ^ w : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) - ((2 ^ (w * M) : ℕ) : ℤ) * ((2 ^ (w * M) : ℕ) : ℤ) -
      ((2 ^ (w * (M * M)) : ℕ) : ℤ) * ((2 ^ (w * (M * M)) : ℕ) : ℤ)
    simp [ev]; ring

theorem degP_iff {k : ℕ} : ∀ {p : Poly}, degP k p = true → Dg k p
  | [], _ => fun _ h => absurd h (by simp)
  | t :: p, h => by
    obtain ⟨a, h⟩ := and2_iff.mp h; obtain ⟨b, h⟩ := and2_iff.mp h; obtain ⟨c, h⟩ := and2_iff.mp h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨Nat.le_of_ble_eq_true a, Nat.le_of_ble_eq_true b, Nat.le_of_ble_eq_true c⟩
    · exact degP_iff h s hs
theorem Rep.poly {k : ℕ} : ∀ {p : Poly}, Dg k p → Rep w M (nrmP p) k (polyK w M p) fun x y z => ev x y z p
  | [], _ => Rep.zero
  | t :: p, h => ((Rep.term t (h t List.mem_cons_self)).add (Rep.poly fun s hs => h s (List.mem_cons_of_mem _ hs))).congr (fun _ _ _ => rfl) rfl
theorem basK_eq : ∀ (l : List Poly) (k : List ℤ → ℤ), basK w M l k = k (l.map (polyK w M))
  | [], _ => rfl
  | _ :: l, k => by show forceI _ _ = _; rw [forceI_eq, basK_eq l]; rfl
theorem Rep.lin {k : ℕ} : ∀ (cs : List ℤ) (bs : List Poly), degB k bs = true → ∃ f, Rep w M (8 * absL cs) k (linK cs (bs.map (polyK w M))) f
  | [], _, _ => ⟨_, Rep.zero⟩
  | _ :: _, [], _ => ⟨_, Rep.zero.mono (Nat.zero_le _) le_rfl⟩
  | c :: cs, b :: bs, h => by
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    obtain ⟨h1, h3⟩ := and2_iff.mp h1
    obtain ⟨f, r⟩ := Rep.lin cs bs h2
    refine ⟨_, ((((Rep.const (m := 0) c).mul (Rep.poly (degP_iff h1))).mono le_rfl (by omega)).add r).mono ?_ le_rfl⟩
    have h3 : nrmP b ≤ 8 := Nat.le_of_ble_eq_true h3
    show c.natAbs * nrmP b + 8 * absL cs ≤ 8 * (c.natAbs + absL cs)
    have := Nat.mul_le_mul_left c.natAbs h3
    omega
theorem Rep.rows {k : ℕ} {bs : List Poly} (h : degB k bs = true) : ∀ (l : List (List ℤ)) {s : ℤ} {n : ℕ} {f : ℝ → ℝ → ℝ → ℝ}, Rep w M n (2 * k) s f → (∀ x y z, 0 ≤ f x y z) →
    ∃ f, Rep w M (nrows l n) (2 * k) (rowsK (bs.map (polyK w M)) l s) f ∧ ∀ x y z, 0 ≤ f x y z
  | [], _, _, f, r, p => ⟨f, r, p⟩
  | c :: l, s, n, _, r, p => by
    obtain ⟨g, q⟩ := Rep.lin (w := w) (M := M) c bs h
    have t := Rep.rows h l (r.add ((q.mul q).mono (m' := 2 * k) le_rfl (by omega))) fun x y z => add_nonneg (p x y z) (mul_self_nonneg _)
    have e1 : nrows (c :: l) n = nrows l (n + 8 * absL c * (8 * absL c)) := by show force _ _ = _; rw [force_eq, force_eq]; rfl
    have e2 : rowsK (bs.map (polyK w M)) (c :: l) s = rowsK (bs.map (polyK w M)) l (s + linK c (bs.map (polyK w M)) * linK c (bs.map (polyK w M))) := by
      show forceI _ _ = _; rw [forceI_eq, forceI_eq]; rfl
    rw [e1, e2]; exact t

end Lines.TriK
end

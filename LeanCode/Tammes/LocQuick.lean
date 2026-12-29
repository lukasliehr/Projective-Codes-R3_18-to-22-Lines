import Tammes.LocQuickK
import Tammes.LocFastP

/-! # The quick form of the check of the passes accepts only what the first form accepts

`Frame.quick_fast`: `Frame.quick = true` implies `Frame.fast = true` (Tammes/LocFastK.lean); then `Frame.goes_quick`, `Frame.goes_quick7`. -/

noncomputable section
namespace Tammes.Loc.K.Ps

/-- equality checked by the kernel only -/
elab "kernel_refl" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "no equation"
  g.assign (← Lean.Meta.mkEqRefl a)

theorem fv_eq (e : ℕ) (f : ℕ → Bool) : fv e f = f e := by cases e <;> rfl
theorem mi_eq (H X Y : ℕ) (k : ℕ → ℕ → Bool) : mn2 H X Y k = k (mi H X Y) (ma H X Y) := by unfold mn2; simp only [fc_eq]; rfl

/-! ## the determinant -/
theorem md_eq (a1 a2 b1 b2 c1 c2 : ℕ) (k : Bool → ℕ → ℕ → ℕ → Bool) : md a1 a2 b1 b2 c1 c2 k =
    k (orB (dc a1 b2 c2) (ic a2 b1 c1)) (iN (dc a1 b2 c2) a2 a1) (iN (dc a1 b2 c2) a1 a2) (qN (orB (dc a1 b2 c2) (ic a2 b1 c1)) a1 a2) := by
  unfold md dc ic
  cases Nat.ble (Nat.mul b2 c2) (Nat.mul 4294967296 a1)
  · cases Nat.ble (Nat.mul 4294967296 a2) (Nat.mul b1 c1)
    · dsimp only; rw [fc_eq]; rfl
    · rfl
  · rfl
theorem lsr_sub (a b : ℕ) (k : ℕ → Bool) : lsr a b k = k (Nat.sub a (Nat.sub a b)) := by
  unfold lsr
  cases h : Nat.ble a b
  · have h : ¬ a ≤ b := fun q => by rw [Nat.ble_eq_true_of_le q] at h; cases h
    show k b = k (a - (a - b)); congr 1; omega
  · have h := Nat.le_of_ble_eq_true h
    show k a = k (a - (a - b)); congr 1; omega
theorem gtr_sub (a b : ℕ) (k : ℕ → Bool) : gtr a b k = k (Nat.add b (Nat.sub a b)) := by
  unfold gtr
  cases h : Nat.ble a b
  · have h : ¬ a ≤ b := fun q => by rw [Nat.ble_eq_true_of_le q] at h; cases h
    show k a = k (b + (a - b)); congr 1; omega
  · have h := Nat.le_of_ble_eq_true h
    show k b = k (b + (a - b)); congr 1; omega
theorem two_lsr_eq (o : Bool) (a b : ℕ) {f : ℕ → (ℕ → Bool) → Bool} {g : ℕ → ℕ} (h : ∀ x k, f x k = k (g x)) (k : ℕ → Bool) : two lsr o a b f k = k (twL o (g a) (g b)) := by
  unfold two; cases o
  · dsimp only; rw [h, h, lsr_sub]; rfl
  · dsimp only; rw [h]; rfl
theorem two_gtr_eq (o : Bool) (a b : ℕ) {f : ℕ → (ℕ → Bool) → Bool} {g : ℕ → ℕ} (h : ∀ x k, f x k = k (g x)) (k : ℕ → Bool) : two gtr o a b f k = k (twH o (g a) (g b)) := by
  unfold two; cases o
  · dsimp only; rw [h, h, gtr_sub]; rfl
  · dsimp only; rw [h]; rfl
theorem her_hen (d : ℕ) : ∀ (n r : ℕ) (k : ℕ → Bool), her d n r k = k (hen d n r)
  | 0, _, _ => rfl
  | n + 1, r, k => by
    rw [show her d (n + 1) r k = fc (he d r) fun r => her d n r k from rfl, fc_eq, her_hen d n]; rfl

theorem dQ_eq (x1 x2 y1 y2 z1 z2 s r : ℕ) (k : ℕ → ℕ → ℕ → Bool) : dQ x1 x2 y1 y2 z1 z2 s r k = dF x1 x2 y1 y2 z1 z2 s r k := by
  unfold dF dQ dz0 dz1 dz2 dz3 dz4 dz5
  simp only [md_eq, fv_eq]
  congr 1; congr 1; congr 1
  rw [two_lsr_eq _ _ _ (g := dL2 _ _ _ _ _ _) fun x k => two_lsr_eq _ _ _ (g := dL3 _ _ _ x) (fun y k => two_lsr_eq _ _ _ (g := dN x y) (fun z k => fc_eq _ _) k) k]
  rw [two_gtr_eq _ _ _ (g := dH2 _ _ _ _ _ _) fun x k => two_gtr_eq _ _ _ (g := dH3 _ _ _ x) (fun y k => two_gtr_eq _ _ _ (g := dN x y) (fun z k => fc_eq _ _) k) k]
  simp only [fc_eq, her_hen]
  rfl

/-! ## the linear functions at the control points: the structured form -/
def kaQ (p q : Nat) : Nat := Nat.div 1267650600228229401496703205376 (Nat.sub 18446744073709551616 (Nat.mul p q))
def siQ (p q : Nat) : Nat := Nat.div (Nat.mul (Nat.add p q) 147573952589676412928) (Nat.sub 18446744073709551616 (Nat.mul p q))
def ooQ (h ka si : Nat) : Nat := Nat.mul h (Nat.sub (Nat.mul 3 ka) si)
def lnQ (one h2 W V ka si : Nat) : Nat := Nat.sub (Nat.add (Nat.mul ka W) (Nat.mul (Nat.mul h2 ka) one)) (Nat.mul si V)
def lfQ (one o d y A : Nat) : Nat := Nat.add (Nat.mul y A) (Nat.mul (Nat.mul o d) one)
def ofQ (one o s : Nat) : Nat := Nat.mul (Nat.sub 316912650057057350374175801344 (Nat.mul o s)) one
def loQ (H a a' b b' e : Nat) : Nat := Nat.add (Nat.add (mi H a a') (mi H b b')) e
def hiQ (H a a' b b' e : Nat) : Nat := Nat.add (Nat.add (ma H a a') (ma H b b')) e
def trQ (M WA c L : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.sub (Nat.add L c) WA) 36) M
def scQ (one s L : Nat) : Nat := Nat.add (Nat.mul s L) (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 s)) one)

def cz5 (H one sl sh r lo hi : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  fv (mi H (scQ one sl lo) (scQ one sh lo)) (cz6 (ma H (scQ one sl hi) (scQ one sh hi)) r k)
def cz4 (H one M cl ch WA sl sh r l1 l2 l3 h1 h2 h3 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  cz5 H one sl sh r (trQ M WA cl (mi H (mi H l1 l2) l3)) (trQ M WA ch (ma H (ma H h1 h2) h3)) k
def cz3 (H one M cl ch WA sl sh r a1 a1' b1 b1' e1 a2 a2' b2 b2' e2 a3 a3' b3 b3' e3 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  cz4 H one M cl ch WA sl sh r (loQ H a1 a1' b1 b1' e1) (loQ H a2 a2' b2 b2' e2) (loQ H a3 a3' b3 b3' e3) (hiQ H a1 a1' b1 b1' e1) (hiQ H a2 a2' b2 b2' e2) (hiQ H a3 a3' b3 b3' e3) k
def cz2 (H one M cl ch WA y1 y2 z1 z2 dy dz s sl sh r o1 A1 B1 o2 A2 B2 o3 A3 B3 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  cz3 H one M cl ch WA sl sh r (lfQ one o1 dy y1 A1) (Nat.mul y2 A1) (lfQ one o1 dz z1 B1) (Nat.mul z2 B1) (ofQ one o1 s)
    (lfQ one o2 dy y1 A2) (Nat.mul y2 A2) (lfQ one o2 dz z1 B2) (Nat.mul z2 B2) (ofQ one o2 s) (lfQ one o3 dy y1 A3) (Nat.mul y2 A3) (lfQ one o3 dz z1 B3) (Nat.mul z2 B3) (ofQ one o3 s) k
def cz1 (H one M h h2 cl ch Wb Wc WA y1 y2 z1 z2 sl sh r k1 s1 k2 s2 k3 s3 : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  nd (Nat.ble k1 549755813888) <| nd (Nat.ble k2 549755813888) <| nd (Nat.ble k3 549755813888) <|
  cz2 H one M cl ch WA y1 y2 z1 z2 (Nat.sub y2 y1) (Nat.sub z2 z1) (Nat.add y2 z2) sl sh r
    (ooQ h k1 s1) (lnQ one h2 Wb Wc k1 s1) (lnQ one h2 Wc Wb k1 s1) (ooQ h k2 s2) (lnQ one h2 Wb Wc k2 s2) (lnQ one h2 Wc Wb k2 s2) (ooQ h k3 s3) (lnQ one h2 Wb Wc k3 s3) (lnQ one h2 Wc Wb k3 s3) k
def cz0 (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 : Nat) (k : Nat → Nat → Nat → Bool) (sl sh r : Nat) : Bool :=
  cz1 H one M h h2 cl ch Wb Wc WA y1 y2 z1 z2 sl sh r (kaQ x1 x1) (siQ x1 x1) (kaQ x1 x2) (siQ x1 x2) (kaQ x2 x2) (siQ x2 x2) k
/-- a corner on one piece, as `cellF` -/
def cellQ (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  dQ x1 x2 y1 y2 z1 z2 s r (cz0 H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 k)


theorem cy0_eq : cy0 = cz0 := by kernel_refl
theorem gF_eq (H one h h2 Wb Wc p q y1 y2 z1 z2 dy dz s : ℕ) (k : ℕ → ℕ → Bool) : gF H one h h2 Wb Wc p q y1 y2 z1 z2 dy dz s k =
    nd (Nat.ble (kaQ p q) 549755813888) (k
      (loQ H (lfQ one (ooQ h (kaQ p q) (siQ p q)) dy y1 (lnQ one h2 Wb Wc (kaQ p q) (siQ p q))) (Nat.mul y2 (lnQ one h2 Wb Wc (kaQ p q) (siQ p q)))
        (lfQ one (ooQ h (kaQ p q) (siQ p q)) dz z1 (lnQ one h2 Wc Wb (kaQ p q) (siQ p q))) (Nat.mul z2 (lnQ one h2 Wc Wb (kaQ p q) (siQ p q))) (ofQ one (ooQ h (kaQ p q) (siQ p q)) s))
      (hiQ H (lfQ one (ooQ h (kaQ p q) (siQ p q)) dy y1 (lnQ one h2 Wb Wc (kaQ p q) (siQ p q))) (Nat.mul y2 (lnQ one h2 Wb Wc (kaQ p q) (siQ p q)))
        (lfQ one (ooQ h (kaQ p q) (siQ p q)) dz z1 (lnQ one h2 Wc Wb (kaQ p q) (siQ p q))) (Nat.mul z2 (lnQ one h2 Wc Wb (kaQ p q) (siQ p q))) (ofQ one (ooQ h (kaQ p q) (siQ p q)) s))) := by
  unfold gF
  simp only [fc_eq, mi_eq]
  kernel_refl
theorem cz0_eq (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 : ℕ) (k : ℕ → ℕ → ℕ → Bool) (sl sh r : ℕ) : cz0 H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 k sl sh r =
    (gF H one h h2 Wb Wc x1 x1 y1 y2 z1 z2 (Nat.sub y2 y1) (Nat.sub z2 z1) (Nat.add y2 z2) fun l1 h1 => gF H one h h2 Wb Wc x1 x2 y1 y2 z1 z2 (Nat.sub y2 y1) (Nat.sub z2 z1) (Nat.add y2 z2) fun l2 h2' =>
     gF H one h h2 Wb Wc x2 x2 y1 y2 z1 z2 (Nat.sub y2 y1) (Nat.sub z2 z1) (Nat.add y2 z2) fun l3 h3 => cz4 H one M cl ch WA sl sh r l1 l2 l3 h1 h2' h3 k) := by
  rw [gF_eq, gF_eq, gF_eq]
  rfl
theorem cz4_eq (H one M cl ch WA sl sh r l1 l2 l3 h1 h2 h3 : ℕ) (k : ℕ → ℕ → ℕ → Bool) : cz4 H one M cl ch WA sl sh r l1 l2 l3 h1 h2 h3 k =
    (mn2 H l1 l2 fun lo _ => mn2 H lo l3 fun lo _ => mn2 H h1 h2 fun _ hi => mn2 H hi h3 fun _ hi =>
      fc (Nat.land (Nat.shiftRight (Nat.sub (Nat.add lo cl) WA) 36) M) fun lo =>
      fc (Nat.land (Nat.shiftRight (Nat.sub (Nat.add hi ch) WA) 36) M) fun hi =>
      fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sl)) one) fun c1 =>
      fc (Nat.mul (Nat.sub 1267650600228229401496703205376 (Nat.mul 4611686018427387904 sh)) one) fun c2 =>
      mn2 H (Nat.add (Nat.mul sl lo) c1) (Nat.add (Nat.mul sh lo) c2) fun lo _ =>
      mn2 H (Nat.add (Nat.mul sl hi) c1) (Nat.add (Nat.mul sh hi) c2) fun _ hi => k lo hi r) := by
  simp only [cz4, cz5, cz6, scQ, trQ, mi_eq, fc_eq, fv_eq]
theorem cellR_eq (H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r : ℕ) (k : ℕ → ℕ → ℕ → Bool) :
    cellR H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r k = cellF H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r k := by
  unfold cellR cellF
  rw [cy0_eq, dQ_eq]
  refine congrArg (dF x1 x2 y1 y2 z1 z2 s r) ?_
  funext sl sh r
  rw [fc_eq, fc_eq, fc_eq, cz0_eq]
  simp only [cz4_eq]

/-! ## the ends of the intervals -/
theorem nthN_eq (l : List ℕ) : ∀ i, nthN l i = l.getD i 0 := by
  induction l with
  | nil => intro i; rfl
  | cons x l ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i
theorem nthI_eq (l : List Iv) : ∀ i, nthI l i = l.getD i ⟨0, 0⟩ := by
  induction l with
  | nil => intro i; rfl
  | cons x l ih => intro i; cases i with
    | zero => rfl
    | succ i => exact ih i

/-- the same end in both forms -/
def SameE (n : ℕ) (a : ℕ → ℕ) (A : Lin) : Prop := ∀ j, a j = A.at n j

theorem sameA (n p a : ℕ) : SameE n (atA n a p) ⟨p, a, 0⟩ := fun j => by
  show (p + j * a) / n = (p + j * a - j * 0) / n
  rw [Nat.mul_zero, Nat.sub_zero]
theorem sameB (n p b : ℕ) : SameE n (atB n b p) ⟨p, 0, b⟩ := fun j => by
  show (p - j * b) / n = (p + j * 0 - j * b) / n
  rw [Nat.mul_zero, Nat.add_zero]
theorem sameC {n : ℕ} (hn : 0 < n) (v : ℕ) : SameE n (atC v) ⟨n * v, 0, 0⟩ := fun j => by
  show v = (n * v + j * 0 - j * 0) / n
  rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero, Nat.mul_div_cancel_left _ hn]

theorem lin_pos (p a n : ℕ) (k : Lin → Bool) : lin (Int.ofNat p) (Int.ofNat a) n k = k ⟨p, a, 0⟩ := by
  show (fc p fun p => fc a fun a => k ⟨p, a, 0⟩) = _
  rw [fc_eq, fc_eq]
theorem lin_neg {p b n : ℕ} (h : n * (b + 1) ≤ p) (k : Lin → Bool) : lin (Int.ofNat p) (Int.negSucc b) n k = k ⟨p, 0, b + 1⟩ := by
  show (fc p fun p => fc (Nat.add b 1) fun b => nd (Nat.ble (Nat.mul n b) p) (k ⟨p, 0, b⟩)) = _
  rw [fc_eq, fc_eq, show Nat.ble (Nat.mul n (Nat.add b 1)) p = true from Nat.ble_eq_true_of_le h]; rfl
theorem add_negSucc {x b : ℕ} (h : b + 1 ≤ x) : Int.add (Int.ofNat x) (Int.negSucc b) = Int.ofNat (x - (b + 1)) := by
  show (x : ℤ) + Int.negSucc b = ((x - (b + 1) : ℕ) : ℤ)
  rw [Int.negSucc_eq]; omega

theorem mvL_lin {n x : ℕ} {d c : ℤ} {g : (ℕ → ℕ) → Bool} (h : mvL n x d g = true) : ∃ a A, g a = true ∧ SameE n a A ∧ ∀ k, linLo true (Int.ofNat x) c d n k = k A := by
  cases d with
  | ofNat a =>
    rw [show mvL n x (Int.ofNat a) g = fv (Nat.mul n x) (gA g n a) from rfl, fv_eq] at h
    exact ⟨_, _, h, sameA n _ a, fun k => lin_pos (n * x) a n k⟩
  | negSucc b =>
    rw [show mvL n x (Int.negSucc b) g = nd (Nat.ble (Nat.mul (Nat.add n 1) (Nat.add b 1)) (Nat.mul n x)) (fv (Nat.sub (Nat.mul n x) (Nat.add b 1)) (gB g n (Nat.add b 1))) from rfl, fv_eq, nd_iff] at h
    obtain ⟨h0, h⟩ := h
    have h0 : (n + 1) * (b + 1) ≤ n * x := Nat.le_of_ble_eq_true h0
    rw [Nat.succ_mul] at h0
    refine ⟨_, _, h, sameB n _ _, fun k => ?_⟩
    show lin (Int.add (Int.ofNat (n * x)) (Int.negSucc b)) (Int.negSucc b) n k = _
    rw [add_negSucc (by omega), lin_neg (by omega)]; rfl
theorem mvH_lin {n x : ℕ} {d c : ℤ} {g : (ℕ → ℕ) → Bool} (h : mvH n x d g = true) : ∃ a A, g a = true ∧ SameE n a A ∧ ∀ k, linHi true (Int.ofNat x) c d n k = k A := by
  cases d with
  | ofNat a =>
    rw [show mvH n x (Int.ofNat a) g = fv (Nat.add (Nat.mul n x) (Nat.add a (Nat.sub n 1))) (gA g n a) from rfl, fv_eq] at h
    refine ⟨_, _, h, sameA n _ a, fun k => ?_⟩
    show lin (Int.ofNat (n * x + a + (n - 1))) (Int.ofNat a) n k = _
    rw [lin_pos, Nat.add_assoc]; rfl
  | negSucc b =>
    rw [show mvH n x (Int.negSucc b) g = nd (Nat.ble (Nat.mul n (Nat.add b 1)) (Nat.mul n x)) (fv (Nat.add (Nat.mul n x) (Nat.sub n 1)) (gB g n (Nat.add b 1))) from rfl, fv_eq, nd_iff] at h
    obtain ⟨h0, h⟩ := h
    have h0 : n * (b + 1) ≤ n * x := Nat.le_of_ble_eq_true h0
    refine ⟨_, _, h, sameB n _ _, fun k => ?_⟩
    show lin (Int.ofNat (n * x + (n - 1))) (Int.negSucc b) n k = _
    rw [lin_neg (by omega)]; rfl
theorem adN_lin {n x : ℕ} (hn : 0 < n) {d s : ℤ} {g : (ℕ → ℕ) → Bool} (h : adN x d g = true) : ∃ a A, g a = true ∧ SameE n a A ∧ (∀ k, linLo false (Int.ofNat x) d s n k = k A) ∧ ∀ k, linHi false (Int.ofNat x) d s n k = k A := by
  cases d with
  | ofNat a =>
    rw [show adN x (Int.ofNat a) g = fv (Nat.add x a) (gC g) from rfl, fv_eq] at h
    exact ⟨_, _, h, sameC hn _, fun k => lin_pos (n * (x + a)) 0 n k, fun k => lin_pos (n * (x + a)) 0 n k⟩
  | negSucc b =>
    rw [show adN x (Int.negSucc b) g = nd (Nat.ble (Nat.add b 1) x) (fv (Nat.sub x (Nat.add b 1)) (gC g)) from rfl, fv_eq, nd_iff] at h
    obtain ⟨h0, h⟩ := h
    have h0 : b + 1 ≤ x := Nat.le_of_ble_eq_true h0
    have e (k) : lin (Int.mul (Int.ofNat n) (Int.add (Int.ofNat x) (Int.negSucc b))) 0 n k = k ⟨n * (x - (b + 1)), 0, 0⟩ := by
      rw [add_negSucc h0]; exact lin_pos (n * (x - (b + 1))) 0 n k
    exact ⟨_, _, h, sameC hn _, e, e⟩

theorem enMv_ends {n x1 x2 : ℕ} {d c : Iv} {f : (ℕ → ℕ) → (ℕ → ℕ) → Bool} (h : enMv n x1 x2 d f = true) :
    ∃ a b A B, f a b = true ∧ SameE n a A ∧ SameE n b B ∧ ∀ g : Lin → Lin → Bool, (linLo true (Int.ofNat x1) c.lo d.lo n fun l => linHi true (Int.ofNat x2) c.hi d.hi n fun h => g l h) = g A B := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨a, A, h, sa, ea⟩ := mvL_lin (c := c.lo) (show mvL n x1 d1 (enMvL n x2 d2 f) = true from h)
  obtain ⟨b, B, h, sb, eb⟩ := mvH_lin (c := c.hi) (show mvH n x2 d2 (f a) = true from h)
  exact ⟨a, b, A, B, h, sa, sb, fun g => (ea _).trans (eb _)⟩
theorem enAd_ends {n x1 x2 : ℕ} (hn : 0 < n) {d s : Iv} {f : (ℕ → ℕ) → (ℕ → ℕ) → Bool} (h : enAd x1 x2 d f = true) :
    ∃ a b A B, f a b = true ∧ SameE n a A ∧ SameE n b B ∧ ∀ g : Lin → Lin → Bool, (linLo false (Int.ofNat x1) d.lo s.lo n fun l => linHi false (Int.ofNat x2) d.hi s.hi n fun h => g l h) = g A B := by
  obtain ⟨d1, d2⟩ := d
  obtain ⟨a, A, h, sa, ea, -⟩ := adN_lin hn (s := s.lo) (show adN x1 d1 (enAdL x2 d2 f) = true from h)
  obtain ⟨b, B, h, sb, -, eb⟩ := adN_lin hn (s := s.hi) (show adN x2 d2 (f a) = true from h)
  exact ⟨a, b, A, B, h, sa, sb, fun g => (ea _).trans (eb _)⟩

theorem endsQ_ends {k ku : Bool} {x d : Iv} {n : ℕ} (hn : 0 < n) {f : (ℕ → ℕ) → (ℕ → ℕ) → Bool} (h : endsQ k ku x d n f = true) :
    ∃ a b A B, f a b = true ∧ SameE n a A ∧ SameE n b B ∧ ∀ g : Lin → Lin → Bool, ends2 k ku x d n g = g A B := by
  obtain ⟨x1, x2⟩ := x
  cases x1 with
  | negSucc _ => cases h
  | ofNat x1 =>
    cases x2 with
    | negSucc _ => cases h
    | ofNat x2 =>
      cases k <;> cases ku
      · exact enMv_ends (c := ⟨0, 0⟩) (show enMv n x1 x2 d f = true from h)
      · exact ⟨_, _, _, _, show f (atC x1) (atC x2) = true from h, sameC hn _, sameC hn _, fun g => by
          show (lin (Int.ofNat (n * x1)) (Int.ofNat 0) n fun l => lin (Int.ofNat (n * x2)) (Int.ofNat 0) n fun h => g l h) = _
          rw [lin_pos, lin_pos]⟩
      · exact enAd_ends hn (s := d) (show enAd x1 x2 d f = true from h)
      · exact enMv_ends (c := d) (show enMv n x1 x2 d f = true from h)

/-! ## pieces, corners, edges, passes -/
theorem piecesQ_eq (H one M h h2 cl ch Wb Wc WA n : ℕ) {a1 a2 b1 b2 c1 c2 : ℕ → ℕ} {A1 A2 B1 B2 C1 C2 : Lin} (e1 : SameE n a1 A1) (e2 : SameE n a2 A2) (e3 : SameE n b1 B1) (e4 : SameE n b2 B2)
    (e5 : SameE n c1 C1) (e6 : SameE n c2 C2) : ∀ (j s r L U : ℕ) (k : ℕ → ℕ → Bool),
    piecesQ H one M h h2 cl ch Wb Wc WA a1 a2 b1 b2 c1 c2 j s r L U k = piecesF H one M h h2 cl ch Wb Wc WA n A1 A2 B1 B2 C1 C2 j s r L U k
  | 0, _, _, _, _, _ => rfl
  | j + 1, s, r, L, U, k => by
    rw [piecesF_succ, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, ← e1 j, ← e2 j, ← e3 j, ← e4 j, ← e5 j, ← e6 j, ← cellR_eq]
    show cellR H one M h h2 cl ch Wb Wc WA (a1 j) (a2 j) (b1 j) (b2 j) (c1 j) (c2 j) s r _ = _
    congr 1
    funext lo hi r
    rw [fc_eq, fc_eq, ← piecesQ_eq H one M h h2 cl ch Wb Wc WA n e1 e2 e3 e4 e5 e6 j]
    show fv (Nat.add L lo) (pq2 _ U hi r) = _
    rw [fv_eq]
    show fv (Nat.add U hi) _ = _
    rw [fv_eq]
    rfl

theorem nd_mono {a b b' : Bool} (h : b = true → b' = true) : nd a b = true → nd a b' = true := fun q => by
  rw [nd_iff] at q ⊢; exact ⟨q.1, h q.2⟩
theorem dF_mono {x1 x2 y1 y2 z1 z2 s r : ℕ} {k k' : ℕ → ℕ → ℕ → Bool} (kk : ∀ a b r, k a b r = true → k' a b r = true) : dF x1 x2 y1 y2 z1 z2 s r k = true → dF x1 x2 y1 y2 z1 z2 s r k' = true := by
  rw [← dQ_eq, ← dQ_eq]
  unfold dQ dz0 dz1 dz2 dz3
  rw [fv_eq, fv_eq]
  unfold dz4 dz5
  exact nd_mono (nd_mono (nd_mono (nd_mono (nd_mono (nd_mono (nd_mono (kk _ _ _)))))))
theorem cellF_mono {H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r : ℕ} {k k' : ℕ → ℕ → ℕ → Bool} (kk : ∀ a b r, k a b r = true → k' a b r = true) :
    cellF H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r k = true → cellF H one M h h2 cl ch Wb Wc WA x1 x2 y1 y2 z1 z2 s r k' = true := by
  rw [← cellR_eq, ← cellR_eq]
  unfold cellR
  rw [cy0_eq, dQ_eq, dQ_eq]
  refine dF_mono fun sl sh r => ?_
  unfold cz0 cz1 cz2 cz3 cz4 cz5 cz6
  rw [fv_eq, fv_eq, fv_eq, fv_eq]
  exact nd_mono (nd_mono (nd_mono (kk _ _ _)))
theorem piecesF_mono {H one M h h2 cl ch Wb Wc WA n : ℕ} {A1 A2 B1 B2 C1 C2 : Lin} {k k' : ℕ → ℕ → Bool} (kk : ∀ x y, k x y = true → k' x y = true) : ∀ (j s r L U : ℕ),
    piecesF H one M h h2 cl ch Wb Wc WA n A1 A2 B1 B2 C1 C2 j s r L U k = true → piecesF H one M h h2 cl ch Wb Wc WA n A1 A2 B1 B2 C1 C2 j s r L U k' = true
  | 0, _, _, _, _ => kk _ _
  | j + 1, s, r, L, U => by
    rw [piecesF_succ, piecesF_succ]
    simp only [fc_eq]
    exact cellF_mono fun lo hi r => piecesF_mono kk j _ _ _ _

theorem corQ_corF {H one M h h2 cl ch : ℕ} {cs : List ℕ} {t : Tm} {st : List Iv} {n : ℕ} (hn : 0 < n) {L U : ℕ} {k k' : ℕ → ℕ → Bool} (kk : ∀ x y, k x y = true → k' x y = true)
    (q : corQ H one M h h2 cl ch cs t st n L U k = true) : corF H one M h h2 cl ch cs t st n L U k' = true := by
  obtain ⟨⟨a, b, c, x, y, z, dx, dy, dz, kx, ky, kz⟩, ix, iy, iz⟩ := t
  have q : fv (Nat.mul 295147905179352825856 (nthN cs a)) (kq1 H one M h h2 cl ch (nthN cs b) (nthN cs c) kx ky kz x y z (nthI st ix) (nthI st iy) (nthI st iz) n L U k) = true := q
  rw [fv_eq, nthN_eq, nthN_eq, nthN_eq, nthI_eq, nthI_eq, nthI_eq] at q
  unfold kq1 at q
  obtain ⟨a1, a2, A1, A2, q, s1, s2, e1⟩ := endsQ_ends hn q
  unfold kq2 at q
  obtain ⟨b1, b2, B1, B2, q, s3, s4, e2⟩ := endsQ_ends hn q
  unfold kq3 at q
  obtain ⟨c1, c2, C1, C2, q, s5, s6, e3⟩ := endsQ_ends hn q
  unfold kq4 at q
  rw [piecesQ_eq H one M h h2 cl ch _ _ _ n s1 s2 s3 s4 s5 s6] at q
  unfold corF
  simp only [fc_eq, ivC_eq]
  rw [e1, e2, e3]
  exact piecesF_mono kk _ _ _ _ _ q

theorem endL_eq (one b JL JU : ℕ) (e : ℤ) (k : ℕ → ℕ → Bool) : endL one b JL JU e k = nd (eO e) (k (eX one b JL JU e) (eX one b JU JL e)) := by
  cases e with
  | ofNat n =>
    show nd _ (fc _ fun c => fc _ fun x => fc _ fun y => k x y) = _
    rw [fc_eq, fc_eq, fc_eq]; rfl
  | negSucc n =>
    show nd _ (fc _ fun c => fc _ fun x => fc _ fun y => k x y) = _
    rw [fc_eq, fc_eq, fc_eq]; rfl

theorem edgesQ_edgesF {H one M h h2 cl ch b : ℕ} {cs : List ℕ} {st : List Iv} {n : ℕ} (hn : 0 < n) : ∀ (es : List (Tm × Tm)) (L U : ℕ) (k k' : List Rec → ℕ → ℕ → Bool) (_ : ∀ R x y, k R x y = true → k' R x y = true),
    edgesQ H one M h h2 cl ch b cs st n es L U k = true → edgesF H one M h h2 cl ch b cs st n es L U k' = true
  | [], _, _, _, _, kk => kk _ _ _
  | e :: es, L, U, k, k', kk => fun q => by
    rw [edgesF_cons]
    refine corQ_corF hn (fun x y q => ?_) (show corQ H one M h h2 cl ch cs e.1 st n 0 0 (eq1 H one M h h2 cl ch b cs st n e (edgesQ H one M h h2 cl ch b cs st n es) L U k) = true from q)
    refine corQ_corF hn (fun jl ju q => ?_) (show corQ H one M h h2 cl ch cs e.2 st n x y (eq2 H one b (nthI st e.1.ix) (edgesQ H one M h h2 cl ch b cs st n es) L U k) = true from q)
    unfold eq2 eq3 at q
    rw [ivC_eq, nthI_eq, fv_eq] at q
    unfold eq4 at q; rw [fv_eq] at q
    unfold eq5 at q; rw [fv_eq] at q
    unfold eq6 at q; rw [fv_eq] at q
    rw [nd_iff, nd_iff] at q
    obtain ⟨q1, q2, q⟩ := q
    rw [ivC_eq, endL_eq, endL_eq, nd_iff, nd_iff, mi_eq, mi_eq, fc_eq, fc_eq]
    exact ⟨q1, q2, edgesQ_edgesF hn es _ _ _ _ (fun R L U q => kk _ _ _ q) q⟩

theorem Pass.runQ_runF {N m : ℕ} {es : List (Tm × Tm)} {p : Pass} {st : List Iv} {k k' : List Iv → Bool} (kk : ∀ s, k s = true → k' s = true) (q : p.runQ N m es st k = true) : p.runF N m es st k' = true := by
  unfold Pass.runQ at q
  unfold Pass.runF
  simp only [nd_iff] at q ⊢
  obtain ⟨n0, n1, m0, m1, el, ne, q⟩ := q
  refine ⟨n0, n1, m0, m1, el, ne, ?_⟩
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq] at q
  rw [fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, fc_eq, colsC_eq]
  refine edgesQ_edgesF ((Nat.blt_eq).mp n0) es _ _ _ _ (fun R L U q => ?_) q
  rw [fc_eq, nd_iff, stC_eq] at q ⊢
  exact ⟨q.1, kk _ q.2⟩

theorem runsQ_runsF {N m : ℕ} {es : List (Tm × Tm)} {fin : List Iv → Bool} : ∀ (l : List Pass) (st : List Iv), runsQ N m es fin l st = true → runsF N m es fin l st = true
  | [], _, q => q
  | _ :: l, _, q => Pass.runQ_runF (fun s => runsQ_runsF l s) q

end Tammes.Loc.K.Ps

namespace Tammes.Loc.K
open Ps

theorem Frame.quick_fast {F : Frame} {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (q : F.quick start l fin = true) : F.fast start l fin = true := by
  unfold Frame.quick at q
  unfold Frame.fast
  rw [Bool.and_eq_true] at q ⊢
  exact ⟨q.1, runsQ_runsF l start q.2⟩
theorem Frame.goes_quick (F : Frame) (ok : F.ok = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.quick start l fin = true) : F.Goes start fin := F.goes_fast ok (F.quick_fast g)
theorem Frame.goes_quick7 (F : Frame) {A : List N3} (ok : F.ok7 A = true) {start : List Iv} {l : List Pass} {fin : List Iv → Bool} (g : F.quick start l fin = true) : F.Goes start fin := F.goes_fast7 ok (F.quick_fast g)

end Tammes.Loc.K
end
#print axioms Tammes.Loc.K.Frame.goes_quick
#print axioms Tammes.Loc.K.Frame.goes_quick7

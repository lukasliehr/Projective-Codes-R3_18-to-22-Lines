import Tammes.FaceSec
import Tammes.FaceNode

/-! # The tables bound the functions between the nodes

`cell_bd`: on the cell `k ≤ s/u ≤ k + 1`, `i ≤ b ≤ i + 1` the bilinear forms of the tables `U`, `L` bound the four functions of a side. -/
noncomputable section
namespace Tammes.FaceK
open Tammes.Face Real

theorem ct_anti {x y : ℝ} (h0 : 0 < x) (h : x ≤ y) (h1 : y < π) : ct y ≤ ct x := by
  have a := sin_pos_of_pos_of_lt_pi h0 (h.trans_lt h1)
  have b := sin_pos_of_pos_of_lt_pi (h0.trans_le h) h1
  have c := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) (by linarith)
  rw [sin_sub] at c
  unfold ct
  rw [div_le_div_iff₀ b a]; linarith

theorem d_ct {g : ℝ → ℝ} {g' t : ℝ} (h : HasDerivAt g g' t) (h0 : 0 < g t) (h1 : g t < π) : HasDerivAt (fun s => ct (g s)) (-(g' * (1 + ct (g t) ^ 2))) t := by
  have a := (sin_pos_of_pos_of_lt_pi h0 h1).ne'
  refine (h.cos.div h.sin a).congr_deriv ?_
  unfold ct
  field_simp
  ring

/-- the function `j` at the place `b`, level `s` -/
def ff (G : Par) (j : Fin 4) (b s : ℝ) : ℝ := fn (Sr G) (ct (gar G b s)) (ct (thr G s)) j

theorem d_gar_b (G : Par) (s b : ℝ) : HasDerivAt (fun b => gar G b s) (3 * s) b := by
  have := (((((hasDerivAt_id b).const_mul 3).sub_const (G.m : ℝ)).mul_const s).const_add (π / 3))
  simpa [gar] using this
theorem d_gar_s (G : Par) (b s : ℝ) : HasDerivAt (fun s => gar G b s) (3 * b - G.m) s := by
  have := (((hasDerivAt_id s).const_mul (3 * b - G.m)).const_add (π / 3))
  simpa [gar] using this
theorem d_thr (G : Par) (s : ℝ) : HasDerivAt (fun s => thr G s) (-G.m) s := by
  have := (((hasDerivAt_id s).const_mul (G.m : ℝ)).const_sub (π / 3))
  simpa [thr] using this

theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (fun x _ => Real.differentiableAt_arctan x)
    (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith [sq_nonneg x]) (Set.mem_univ y) (Set.mem_univ x)
  simpa using this

theorem omr_sound {S P Q P0 Q0 : ℝ} {o : ℤ} {PI κi : Iv} (h : |omF S P0 Q0 * 2 ^ 30 - (o : ℝ)| ≤ 1024) (hP0 : Mem P0 PI) (hk0 : Mem (kap S Q0)⁻¹ κi)
    (hP : Mem P PI) (hk : Mem (kap S Q)⁻¹ κi) : Mem (omF S P Q) (omr o PI κi) := by
  have a := mem_mul hP0 hk0
  have b := mem_mul hP hk
  have l : |omF S P Q - omF S P0 Q0| ≤ |P * (kap S Q)⁻¹ - P0 * (kap S Q0)⁻¹| := by
    have := arctan_lip (P / kap S Q) (P0 / kap S Q0)
    simpa [omF, div_eq_mul_inv] using this
  unfold Mem at *
  have e : (((omr o PI κi).r : ℕ) : ℝ) = 1024 + 2 * ((mul PI κi).r : ℝ) := by
    show ((1024 + 2 * (mul PI κi).r : ℕ) : ℝ) = _; push_cast; ring
  rw [e, show (omr o PI κi).m = o from rfl]
  generalize ((mul PI κi).r : ℝ) = r at *
  generalize ((mul PI κi).m : ℝ) = m at *
  have t : |P * (kap S Q)⁻¹ - P0 * (kap S Q0)⁻¹| * 2 ^ 30 ≤ 2 * r := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30), ← abs_mul]
    rw [abs_le] at *
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have l' := (mul_le_mul_of_nonneg_right l (by positivity : (0 : ℝ) ≤ 2 ^ 30)).trans t
  rw [show |omF S P Q - omF S P0 Q0| * 2 ^ 30 = |(omF S P Q - omF S P0 Q0) * 2 ^ 30| by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]] at l'
  rw [abs_le] at *
  constructor <;> linarith [l'.1, l'.2, h.1, h.2]

/-- From integers to the hypothesis of `cell_upper` -/
theorem scale {G : Par} {F : Iv} {x : ℝ} {E : ℤ} {a2 : ℤ} (ha : a2 = Int.ofNat (Nat.mul G.a G.a)) (hx : Mem x F) :
    (Int.mul (Int.sub (Int.ofNat F.r) F.m) a2 ≤ Int.mul E 9671406556917033397649408 → -x * ur G ^ 2 ≤ 8 * ((E : ℝ) / 2 ^ 30)) ∧
    (Int.mul (Int.add (Int.ofNat F.r) F.m) a2 ≤ Int.mul E 9671406556917033397649408 → x * ur G ^ 2 ≤ 8 * ((E : ℝ) / 2 ^ 30)) := by
  have e : (a2 : ℝ) = (G.a : ℝ) ^ 2 := by rw [ha]; show (((G.a * G.a : ℕ) : ℤ) : ℝ) = _; push_cast; ring
  rw [mem_iff] at hx
  have u : ur G ^ 2 = (G.a : ℝ) ^ 2 / 2 ^ 80 := by unfold ur; ring
  have p : 0 ≤ (G.a : ℝ) ^ 2 := by positivity
  rw [u]
  constructor
  · intro h
    have h' : ((F.r : ℝ) - F.m) * (a2 : ℝ) ≤ E * 9671406556917033397649408 := by
      have : (((F.r : ℤ) - F.m) * a2 : ℤ) ≤ E * 9671406556917033397649408 := h
      exact_mod_cast this
    rw [e] at h'
    have : (-x * 2 ^ 30) * (G.a : ℝ) ^ 2 ≤ (F.r - F.m) * (G.a : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hx.1]) p
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro h
    have h' : ((F.r : ℝ) + F.m) * (a2 : ℝ) ≤ E * 9671406556917033397649408 := by
      have : (((F.r : ℤ) + F.m) * a2 : ℤ) ≤ E * 9671406556917033397649408 := h
      exact_mod_cast this
    rw [e] at h'
    have : (x * 2 ^ 30) * (G.a : ℝ) ^ 2 ≤ (F.r + F.m) * (G.a : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hx.2]) p
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- general hypotheses on the parameters -/
structure POK (G : Par) : Prop where
  hd : 0 < G.cd
  hG : G.K * G.m * G.a ≤ 2 ^ 40
  ha : 0 < G.a

theorem POK.u0 {G : Par} (H : POK G) : 0 < ur G := by
  have := H.ha
  unfold ur; positivity

theorem level_bd {G : Par} (H : POK G) {r k i : ℕ} (hk : k ≤ G.K) (hi : i < G.m) (R : RowOK G r k) (h : levelOK G r k = true) {l : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∀ j : Fin 4, (0 ≤ nd r i (13 + 2 * j) ∧ 0 ≤ nd r i (14 + 2 * j)) ∧
      ff G j (i + l) (k * ur G) ≤ (1 - l) * ff G j i (k * ur G) + l * ff G j (i + 1) (k * ur G) + (nd r i (13 + 2 * j) : ℝ) / 2 ^ 30 ∧
      (1 - l) * ff G j i (k * ur G) + l * ff G j (i + 1) (k * ur G) - (nd r i (14 + 2 * j) : ℝ) / 2 ^ 30 ≤ ff G j (i + l) (k * ur G) := by
  have u0 := H.u0
  have s1 : (k : ℝ) * ur G ≤ G.K * ur G := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) u0.le
  have s0 : 0 ≤ (k : ℝ) * ur G := by positivity
  have im : ((i : ℝ) + 1) ≤ G.m := by exact_mod_cast hi
  unfold levelOK at h
  rw [forceI_eq] at h
  obtain ⟨L, HL, hμ, h⟩ := level_sound H.hd h (mem_near (r := 2) (by exact_mod_cast R.Q)) (mem_near (r := 16) (by exact_mod_cast R.κ))
  rw [forceI_eq] at h
  obtain ⟨al, mal, h⟩ := step h (mem_cst (Int.ofNat (Nat.mul 3 k)))
  rw [show ((Int.ofNat (Nat.mul 3 k) : ℤ) : ℝ) = 3 * k by show (((3 * k : ℕ) : ℤ) : ℝ) = _; push_cast; ring] at mal
  have h := all_iff.mp h i hi
  have rg : ∀ b : ℝ, (i : ℝ) ≤ b → b ≤ i + 1 → 0 < gar G b (k * ur G) ∧ gar G b (k * ur G) < π := fun b b0 b1 =>
    gar_range H.hG (le_trans (Nat.cast_nonneg _) b0) (b1.trans im) s0 s1
  have mP : ∀ b : ℝ, (i : ℝ) ≤ b → b ≤ i + 1 → Mem (ct (gar G b (k * ur G))) (hull (nd r i 0) (nd r (Nat.add i 1) 0) 2) := fun b b0 b1 => by
    refine mem_hull (w := 2) (by exact_mod_cast R.P i hi.le) (by exact_mod_cast R.P (i + 1) hi) (Or.inr ⟨?_, ?_⟩)
    · refine ct_anti (rg b b0 b1).1 ?_ (by push_cast; exact (rg _ (by linarith) le_rfl).2)
      unfold gar; push_cast; nlinarith
    · refine ct_anti (rg i le_rfl (by linarith)).1 ?_ (rg b b0 b1).2
      unfold gar; nlinarith
  rw [forceV_eq, forceV_eq] at h
  have key : ∀ b : ℝ, (i : ℝ) ≤ b → b ≤ i + 1 → ∀ j : Fin 4,
      (0 ≤ nd r i (13 + 2 * j) ∧ 0 ≤ nd r i (14 + 2 * j)) ∧
      -fn2 (Sr G) (3 * k) 0 (ct (gar G b (k * ur G))) (ct (thr G (k * ur G))) j * ur G ^ 2 ≤ 8 * ((nd r i (13 + 2 * j) : ℝ) / 2 ^ 30) ∧
      fn2 (Sr G) (3 * k) 0 (ct (gar G b (k * ur G))) (ct (thr G (k * ur G))) j * ur G ^ 2 ≤ 8 * ((nd r i (14 + 2 * j) : ℝ) / 2 ^ 30) := by
    intro b b0 b1
    have mo := omr_sound (S := Sr G) (P0 := ct (gar G i (k * ur G))) (Q0 := ct (thr G (k * ur G))) (by exact_mod_cast R.F i hi.le 0) (mP i le_rfl (by linarith)) HL.ki (mP b b0 b1) HL.ki
    obtain ⟨F, mF, e⟩ := second_sound HL h mal (mP b b0 b1) mo
    rw [hμ, show -((0 : ℤ) : ℝ) = 0 by simp] at mF
    simp only [and2_iff, lv2, leI_iff] at e
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩ := e
    intro j
    match j with
    | 0 => exact ⟨⟨a3, a4⟩, (scale rfl (mF 0)).1 a1, (scale rfl (mF 0)).2 a2⟩
    | 1 => exact ⟨⟨b3, b4⟩, (scale rfl (mF 1)).1 b1, (scale rfl (mF 1)).2 b2⟩
    | 2 => exact ⟨⟨c3, c4⟩, (scale rfl (mF 2)).1 c1, (scale rfl (mF 2)).2 c2⟩
    | 3 => exact ⟨⟨d3, d4⟩, (scale rfl (mF 3)).1 d1, (scale rfl (mF 3)).2 d2⟩
  intro j
  have nn := (key i le_rfl (by linarith) j).1
  refine ⟨nn, ?_⟩
  -- the variable `t = u b`
  have un : ur G ≠ 0 := u0.ne'
  have bb : ∀ t ∈ Set.Icc ((i : ℝ) * ur G) (((i : ℝ) + 1) * ur G), (i : ℝ) ≤ t / ur G ∧ t / ur G ≤ i + 1 := fun t ht =>
    ⟨(le_div_iff₀ u0).mpr ht.1, (div_le_iff₀ u0).mpr ht.2⟩
  have dg : ∀ t, HasDerivAt (fun t => gar G (t / ur G) (k * ur G)) (3 * k) t := fun t => by
    have := (d_gar_b G (k * ur G) (t / ur G)).comp t ((hasDerivAt_id t).div_const (ur G))
    refine this.congr_deriv ?_
    field_simp
  have dq : ∀ t : ℝ, HasDerivAt (fun _ => ct (thr G (k * ur G))) (-(0 * (1 + ct (thr G (k * ur G)) ^ 2))) t := fun t => by simpa using hasDerivAt_const t _
  have e1 : ∀ x : ℝ, ff G j x (k * ur G) = (fun t => ff G j (t / ur G) (k * ur G)) (x * ur G) := fun x => by simp only []; rw [mul_div_cancel_right₀ _ un]
  have D1 : ∀ t ∈ Set.Icc ((i : ℝ) * ur G) (((i : ℝ) + 1) * ur G), HasDerivAt (fun t => ff G j (t / ur G) (k * ur G))
      (fn1 (Sr G) (3 * k) 0 (ct (gar G (t / ur G) (k * ur G))) (ct (thr G (k * ur G))) j) t := fun t ht =>
    d_fn (d_ct (dg t) (rg _ (bb t ht).1 (bb t ht).2).1 (rg _ (bb t ht).1 (bb t ht).2).2) (dq t) R.pos j
  have D2 : ∀ t ∈ Set.Icc ((i : ℝ) * ur G) (((i : ℝ) + 1) * ur G), HasDerivAt (fun t => fn1 (Sr G) (3 * k) 0 (ct (gar G (t / ur G) (k * ur G))) (ct (thr G (k * ur G))) j)
      (fn2 (Sr G) (3 * k) 0 (ct (gar G (t / ur G) (k * ur G))) (ct (thr G (k * ur G))) j) t := fun t ht =>
    d_fn1 (d_ct (dg t) (rg _ (bb t ht).1 (bb t ht).2).1 (rg _ (bb t ht).1 (bb t ht).2).2) (dq t) R.pos j
  rw [e1 (i + l), e1 i, e1 (i + 1)]
  have n1 : (0 : ℝ) ≤ (nd r i (13 + 2 * j) : ℝ) / 2 ^ 30 := div_nonneg (by exact_mod_cast nn.1) (by positivity)
  have n2 : (0 : ℝ) ≤ (nd r i (14 + 2 * j) : ℝ) / 2 ^ 30 := div_nonneg (by exact_mod_cast nn.2) (by positivity)
  constructor
  · exact cell_upper u0 l0 l1 n1 D1 D2 (fun t ht => (key _ (bb t ht).1 (bb t ht).2 j).2.1)
  · have := cell_upper u0 l0 l1 n2 (fun t ht => (D1 t ht).neg) (fun t ht => (D2 t ht).neg) (fun t ht => by simpa using (key _ (bb t ht).1 (bb t ht).2 j).2.2)
    simp only [Pi.neg_apply] at this
    linarith

theorem maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  rcases h : Nat.ble a b with _ | _
  · have : ¬ a ≤ b := fun q => by rw [Nat.ble_eq_true_of_le q] at h; cases h
    show a = max a b; omega
  · have := Nat.le_of_ble_eq_true h
    show b = max a b; omega

/-- between the least and the largest of four numbers -/
theorem mem_hull4 {x : ℝ} {a b c d : ℤ} (h0 : (a : ℝ) - 2 ≤ x * 2 ^ 30 ∨ (b : ℝ) - 2 ≤ x * 2 ^ 30 ∨ (c : ℝ) - 2 ≤ x * 2 ^ 30 ∨ (d : ℝ) - 2 ≤ x * 2 ^ 30)
    (h1 : x * 2 ^ 30 ≤ a + 2 ∨ x * 2 ^ 30 ≤ b + 2 ∨ x * 2 ^ 30 ≤ c + 2 ∨ x * 2 ^ 30 ≤ d + 2) : Mem x (hull4 a b c d) := by
  unfold hull4
  rw [forceI_eq]
  generalize Int.shiftRight (Int.add (Int.add a b) (Int.add c d)) 2 = m
  have e : ((Nat.add 2 (maxN (maxN (Int.natAbs (Int.sub a m)) (Int.natAbs (Int.sub b m))) (maxN (Int.natAbs (Int.sub c m)) (Int.natAbs (Int.sub d m)))) : ℕ) : ℝ)
      = 2 + max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) := by
    rw [maxN_eq, maxN_eq, maxN_eq]
    show ((2 + _ : ℕ) : ℝ) = _
    push_cast
    simp only [show ∀ p q : ℤ, Int.sub p q = p - q from fun _ _ => rfl, natAbs_cast, Int.cast_sub]
  unfold Mem
  rw [e]
  have q1 : |(a : ℝ) - m| ≤ max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) := le_max_of_le_left (le_max_left _ _)
  have q2 : |(b : ℝ) - m| ≤ max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) := le_max_of_le_left (le_max_right _ _)
  have q3 : |(c : ℝ) - m| ≤ max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) := le_max_of_le_right (le_max_left _ _)
  have q4 : |(d : ℝ) - m| ≤ max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) := le_max_of_le_right (le_max_right _ _)
  generalize max (max |(a : ℝ) - m| |(b : ℝ) - m|) (max |(c : ℝ) - m| |(d : ℝ) - m|) = M at *
  rw [abs_le] at *
  constructor
  · rcases h0 with h | h | h | h <;> linarith [q1.1, q2.1, q3.1, q4.1]
  · rcases h1 with h | h | h | h <;> linarith [q1.2, q2.2, q3.2, q4.2]

theorem invK_true {e : Iv} {f : Iv → Bool} (h : invK e f = true) : pos e = true ∧ f (inv e) = true := by
  unfold invK at h
  rw [and2_iff, forceV_eq] at h; exact h

/-- As `level_sound`, with the same data for all `Q` in the interval. -/
theorem level_all {G : Par} (hd : 0 < G.cd) {QI κI : Iv} {μ : ℤ} {f : Lv → Bool} (h : level G QI κI μ f = true) :
    ∃ L, f L = true ∧ L.μ = μ ∧ ∀ Q, Mem Q QI → Mem (kap (Sr G) Q) κI → LvOK (Sr G) Q L := by
  unfold level at h
  simp only [forceV_eq] at h
  obtain ⟨p1, h⟩ := invK_true h
  obtain ⟨p2, h⟩ := invK_true h
  refine ⟨_, h, rfl, fun Q hQ hκ => ?_⟩
  clear h
  have m1 := mem_mul hQ hQ
  have m2 := mem_add mem_one m1
  have m3 := mem_sS hd m2
  have m4 := mem_sub mem_one m3
  have m7 := mem_scl μ hQ
  have m8 := mem_mul m7 m3
  have m9 := mem_mul m8 m8
  have m10 := mem_add (mem_scl (Int.mul μ μ) (mem_mul m3 (mem_add mem_one (mem_scl 3 m1)))) (mem_mul m9 (mem_inv m4 p2))
  constructor
  · exact m2
  · exact m3
  · exact m4
  · exact mem_inv hκ p1
  · exact m8
  · exact m9
  · exact m10
  · exact m7
  · rw [p2_eq]; exact m4.pos p2

/-- the reserve `V` in the unit `2^-83 a²` is below the reserve at the corners -/
theorem strip_bd {G : Par} (H : POK G) {r0 r1 k i : ℕ} (hk : k < G.K) (hi : i < G.m) (R0 : RowOK G r0 k) (R1 : RowOK G r1 (k + 1)) (h : strip G r0 r1 = true)
    {b l : ℝ} (b0 : (i : ℝ) ≤ b) (b1 : b ≤ i + 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) :
    ∀ j : Fin 4, ∃ eu el : ℝ,
      ff G j b ((k + l) * ur G) ≤ (1 - l) * ff G j b (k * ur G) + l * ff G j b ((k + 1) * ur G) + eu / 2 ^ 30 ∧
      (1 - l) * ff G j b (k * ur G) + l * ff G j b ((k + 1) * ur G) - el / 2 ^ 30 ≤ ff G j b ((k + l) * ur G) ∧
      eu ≤ su r0 i i (1 + j) (2 * j) ∧ eu ≤ su r0 (i + 1) i (1 + j) (2 * j) ∧ eu ≤ su r1 i i (1 + j) (2 * j) ∧ eu ≤ su r1 (i + 1) i (1 + j) (2 * j) ∧
      el ≤ sl r0 i i (1 + j) (2 * j + 1) ∧ el ≤ sl r0 (i + 1) i (1 + j) (2 * j + 1) ∧ el ≤ sl r1 i i (1 + j) (2 * j + 1) ∧ el ≤ sl r1 (i + 1) i (1 + j) (2 * j + 1) := by
  have u0 := H.u0
  have kk : ((k : ℝ) + 1) ≤ G.K := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have im : ((i : ℝ) + 1) ≤ G.m := by exact_mod_cast hi
  have rg : ∀ b s : ℝ, 0 ≤ b → b ≤ G.m → s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G) → 0 < gar G b s ∧ gar G b s < π := fun b s b0 b1 hs =>
    gar_range H.hG b0 b1 (le_trans (by positivity) hs.1) (hs.2.trans (mul_le_mul_of_nonneg_right kk u0.le))
  have s_a : (k : ℝ) * ur G ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G) := ⟨le_rfl, by nlinarith⟩
  have s_b : ((k : ℝ) + 1) * ur G ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G) := ⟨by nlinarith, le_rfl⟩
  have RP : ∀ i' ≤ G.m, |ct (gar G i' ((k + 1) * ur G)) * 2 ^ 30 - (nd r1 i' 0 : ℝ)| ≤ 2 := fun i' h => by have := R1.P i' h; push_cast at this; exact this
  have RQ : |ct (thr G ((k + 1) * ur G)) * 2 ^ 30 - (nd r1 0 0 : ℝ)| ≤ 2 := by have := R1.Q; push_cast at this; exact this
  have Rκ : |kap (Sr G) (ct (thr G ((k + 1) * ur G))) * 2 ^ 30 - (fd r1 0 : ℝ)| ≤ 16 := by have := R1.κ; push_cast at this; exact this
  have Rp : 0 < Face.p2 (Sr G) (ct (thr G ((k + 1) * ur G))) := by have := R1.pos; push_cast at this; exact this
  have m0 : (0 : ℝ) ≤ G.m := Nat.cast_nonneg _
  have S0 : 0 ≤ Sr G := div_nonneg (Nat.cast_nonneg _) (by positivity)
  -- `Q` and `κ`
  have Qmon : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), ∀ s' ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), s ≤ s' → ct (thr G s) ≤ ct (thr G s') := fun s hs s' hs' h => by
    refine ct_anti ?_ ?_ ?_
    · rw [thr_eq]; exact (rg 0 s' le_rfl m0 hs').1
    · unfold thr; nlinarith
    · rw [thr_eq]; exact (rg 0 s le_rfl m0 hs).2
  have Qpos : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), 0 ≤ ct (thr G s) := fun s hs => by
    have a : 0 < thr G s := by rw [thr_eq]; exact (rg 0 s le_rfl m0 hs).1
    have b : thr G s ≤ π / 2 := by
      have : 0 ≤ (G.m : ℝ) * s := mul_nonneg m0 (le_trans (by positivity) hs.1)
      unfold thr; linarith [pi_pos]
    exact div_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, b⟩) (sin_pos_of_pos_of_lt_pi a (by linarith [pi_pos])).le
  have p2mon : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), ∀ s' ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), s ≤ s' → Face.p2 (Sr G) (ct (thr G s')) ≤ Face.p2 (Sr G) (ct (thr G s)) := fun s hs s' hs' h => by
    have a := Qmon s hs s' hs' h
    have b := Qpos s hs
    have c : ct (thr G s) ^ 2 ≤ ct (thr G s') ^ 2 := pow_le_pow_left₀ b a 2
    unfold Face.p2
    have := mul_le_mul_of_nonneg_left c S0
    linarith
  have ppos : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), 0 < Face.p2 (Sr G) (ct (thr G s)) := fun s hs => Rp.trans_le (p2mon s hs _ s_b hs.2)
  have mQ : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), Mem (ct (thr G s)) (hull (nd r0 0 0) (nd r1 0 0) 2) := fun s hs =>
    mem_hull (w := 2) (by exact_mod_cast R0.Q) (by exact_mod_cast RQ) (Or.inl ⟨Qmon _ s_a s hs hs.1, Qmon s hs _ s_b hs.2⟩)
  have mκ : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), Mem (kap (Sr G) (ct (thr G s))) (hull (fd r0 0) (fd r1 0) 16) := fun s hs =>
    mem_hull (w := 16) (by exact_mod_cast R0.κ) (by exact_mod_cast Rκ) (Or.inr ⟨Real.sqrt_le_sqrt (p2mon s hs _ s_b hs.2), Real.sqrt_le_sqrt (p2mon _ s_a s hs hs.1)⟩)
  unfold strip at h
  rw [forceV_eq, forceV_eq] at h
  obtain ⟨L, h, hμ, HL⟩ := level_all H.hd h
  rw [forceI_eq] at h
  have h := all_iff.mp h i hi
  rw [forceV_eq, forceV_eq, forceV_eq] at h
  have mal : Mem (3 * b - G.m) ⟨Int.mul (Int.sub (Int.ofNat (Nat.add (Nat.mul 6 i) 3)) (Int.ofNat (Nat.mul 2 G.m))) 536870912, 1610612736⟩ := by
    unfold Mem
    rw [show ((Int.mul (Int.sub (Int.ofNat (Nat.add (Nat.mul 6 i) 3)) (Int.ofNat (Nat.mul 2 G.m))) 536870912 : ℤ) : ℝ) = (((6 * i + 3 : ℕ) : ℝ) - ((2 * G.m : ℕ) : ℝ)) * 536870912 by
      show (((((6 * i + 3 : ℕ) : ℤ) - ((2 * G.m : ℕ) : ℤ)) * 536870912 : ℤ) : ℝ) = _; push_cast; ring]
    push_cast
    rw [abs_le]; constructor <;> norm_num <;> linarith
  have bm : b ≤ G.m := b1.trans im
  have bp : 0 ≤ b := i0.trans b0
  have mP : ∀ b : ℝ, (i : ℝ) ≤ b → b ≤ i + 1 → ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G),
      Mem (ct (gar G b s)) (hull4 (nd r0 i 0) (nd r0 (Nat.add i 1) 0) (nd r1 i 0) (nd r1 (Nat.add i 1) 0)) := fun b b0 b1 s hs => by
    have s0 : 0 ≤ s := le_trans (by positivity) hs.1
    have A := rg b s (i0.trans b0) (b1.trans im) hs
    have A0 := rg i s i0 (by linarith) hs
    have A1 := rg (i + 1) s (by linarith) im hs
    have x0 : ct (gar G b s) ≤ ct (gar G i s) := ct_anti A0.1 (by unfold gar; nlinarith) A.2
    have x1 : ct (gar G (i + 1) s) ≤ ct (gar G b s) := ct_anti A.1 (by unfold gar; nlinarith) A1.2
    have B0 := R0.P i hi.le
    have B1 := R0.P (i + 1) hi
    have B2 := RP i hi.le
    have B3 := RP (i + 1) hi
    push_cast at B1 B3
    rw [abs_le] at B0 B1 B2 B3
    refine mem_hull4 ?_ ?_
    · rcases le_total 0 (3 * ((i : ℝ) + 1) - G.m) with g | g
      · have := ct_anti A1.1 (y := gar G (i + 1) ((k + 1) * ur G)) (by have := mul_le_mul_of_nonneg_left hs.2 g; unfold gar; linarith) (rg _ _ (by linarith) im s_b).2
        right; right; right; show (nd r1 (i + 1) 0 : ℝ) - 2 ≤ _; linarith [B3.1, B3.2]
      · have := ct_anti A1.1 (y := gar G (i + 1) (k * ur G)) (by have := mul_le_mul_of_nonpos_left hs.1 g; unfold gar; linarith) (rg _ _ (by linarith) im s_a).2
        right; left; show (nd r0 (i + 1) 0 : ℝ) - 2 ≤ _; linarith [B1.1, B1.2]
    · rcases le_total 0 (3 * (i : ℝ) - G.m) with g | g
      · have := ct_anti (rg i _ i0 (by linarith) s_a).1 (y := gar G i s) (by have := mul_le_mul_of_nonneg_left hs.1 g; unfold gar; linarith) A0.2
        left; linarith [B0.1, B0.2]
      · have := ct_anti (rg i _ i0 (by linarith) s_b).1 (y := gar G i s) (by have := mul_le_mul_of_nonpos_left hs.2 g; unfold gar; linarith) A0.2
        right; right; left; linarith [B2.1, B2.2]
  have key : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), ∀ j : Fin 4, ∃ F, Mem (fn2 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j) F ∧
      four r0 r1 i (1 + j) (2 * j) (Int.ofNat (Nat.mul G.a G.a)) F = true := fun s hs => by
    have mo := omr_sound (S := Sr G) (P0 := ct (gar G i (k * ur G))) (Q0 := ct (thr G (k * ur G))) (by exact_mod_cast R0.F i hi.le 0) (mP i le_rfl (by linarith) _ s_a)
      (HL _ (mQ _ s_a) (mκ _ s_a)).ki (mP b b0 b1 s hs) (HL _ (mQ s hs) (mκ s hs)).ki
    obtain ⟨F, mF, e⟩ := second_sound (HL _ (mQ s hs) (mκ s hs)) h mal (mP b b0 b1 s hs) mo
    rw [hμ] at mF
    simp only [and2_iff] at e
    obtain ⟨a, b, c, d⟩ := e
    intro j
    refine ⟨F j, by simpa using mF j, ?_⟩
    match j with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact c
    | 3 => exact d
  intro j
  -- the reserves
  have key' : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), ∀ r n, ((r = r0 ∨ r = r1) ∧ (n = i ∨ n = i + 1)) →
      ((0 : ℤ) ≤ su r n i (1 + j) (2 * j) ∧ (0 : ℤ) ≤ sl r n i (1 + j) (2 * j + 1)) ∧
      -fn2 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j * ur G ^ 2 ≤ 8 * ((su r n i (1 + j) (2 * j) : ℝ) / 2 ^ 30) ∧
      fn2 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j * ur G ^ 2 ≤ 8 * ((sl r n i (1 + j) (2 * j + 1) : ℝ) / 2 ^ 30) := by
    intro s hs r n hrn
    obtain ⟨F, mF, e⟩ := key s hs j
    unfold four at e
    rw [forceI_eq, forceI_eq] at e
    simp only [and2_iff, corner, leI_iff] at e
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3, d4⟩⟩ := e
    rcases hrn with ⟨rfl | rfl, rfl | rfl⟩
    · exact ⟨⟨a1, a2⟩, (scale rfl mF).1 a3, (scale rfl mF).2 a4⟩
    · exact ⟨⟨b1, b2⟩, (scale rfl mF).1 b3, (scale rfl mF).2 b4⟩
    · exact ⟨⟨c1, c2⟩, (scale rfl mF).1 c3, (scale rfl mF).2 c4⟩
    · exact ⟨⟨d1, d2⟩, (scale rfl mF).1 d3, (scale rfl mF).2 d4⟩
  have mn : ∀ f : ℕ → ℕ → ℤ, ∃ e : ℤ, (e ≤ f r0 i ∧ e ≤ f r0 (i + 1) ∧ e ≤ f r1 i ∧ e ≤ f r1 (i + 1)) ∧ ∃ r n, ((r = r0 ∨ r = r1) ∧ (n = i ∨ n = i + 1)) ∧ e = f r n := fun f => by
    refine ⟨min (min (f r0 i) (f r0 (i + 1))) (min (f r1 i) (f r1 (i + 1))), ⟨by omega, by omega, by omega, by omega⟩, ?_⟩
    rcases min_choice (min (f r0 i) (f r0 (i + 1))) (min (f r1 i) (f r1 (i + 1))) with h | h <;> rw [h]
    · rcases min_choice (f r0 i) (f r0 (i + 1)) with h | h <;> rw [h]
      · exact ⟨r0, i, ⟨.inl rfl, .inl rfl⟩, rfl⟩
      · exact ⟨r0, i + 1, ⟨.inl rfl, .inr rfl⟩, rfl⟩
    · rcases min_choice (f r1 i) (f r1 (i + 1)) with h | h <;> rw [h]
      · exact ⟨r1, i, ⟨.inr rfl, .inl rfl⟩, rfl⟩
      · exact ⟨r1, i + 1, ⟨.inr rfl, .inr rfl⟩, rfl⟩
  obtain ⟨eu, ⟨u1, u2, u3, u4⟩, ru, nu, cu, hu⟩ := mn fun r n => su r n i (1 + j) (2 * j)
  obtain ⟨el, ⟨v1, v2, v3, v4⟩, rl, nl, cl, hl⟩ := mn fun r n => sl r n i (1 + j) (2 * j + 1)
  refine ⟨eu, el, ?_, ?_, by exact_mod_cast u1, by exact_mod_cast u2, by exact_mod_cast u3, by exact_mod_cast u4, by exact_mod_cast v1, by exact_mod_cast v2, by exact_mod_cast v3, by exact_mod_cast v4⟩
  all_goals
    have D1 : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), HasDerivAt (fun s => ff G j b s) (fn1 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j) s := fun s hs => by
      have t := rg 0 s le_rfl m0 hs
      rw [← thr_eq] at t
      exact d_fn (d_ct (d_gar_s G b s) (rg b s bp bm hs).1 (rg b s bp bm hs).2) (d_ct (d_thr G s) t.1 t.2) (ppos s hs) j
    have D2 : ∀ s ∈ Set.Icc ((k : ℝ) * ur G) (((k : ℝ) + 1) * ur G), HasDerivAt (fun s => fn1 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j)
        (fn2 (Sr G) (3 * b - G.m) (-G.m) (ct (gar G b s)) (ct (thr G s)) j) s := fun s hs => by
      have t := rg 0 s le_rfl m0 hs
      rw [← thr_eq] at t
      exact d_fn1 (d_ct (d_gar_s G b s) (rg b s bp bm hs).1 (rg b s bp bm hs).2) (d_ct (d_thr G s) t.1 t.2) (ppos s hs) j
  · refine cell_upper (f := fun s => ff G j b s) u0 l0 l1 ?_ D1 D2 (fun s hs => ?_)
    · have := (key' _ s_a ru nu cu).1.1
      rw [hu]; exact div_nonneg (by exact_mod_cast this) (by positivity)
    · rw [hu]; exact (key' s hs ru nu cu).2.1
  · have := cell_upper (f := fun s => -ff G j b s) (e := (el : ℝ) / 2 ^ 30) u0 l0 l1 ?_ (fun t ht => (D1 t ht).neg) (fun t ht => (D2 t ht).neg) (fun s hs => ?_)
    · linarith
    · have := (key' _ s_a rl nl cl).1.2
      rw [hl]; exact div_nonneg (by exact_mod_cast this) (by positivity)
    · rw [hl, neg_neg]; exact (key' s hs rl nl cl).2.2

/-- The entries of the tables: `tU j` upper, `tL j` lower, unit `2^-16` -/
def tU (r : ℕ) (j : Fin 4) (i : ℕ) : ℤ := nd r i (5 + 2 * j)
def tL (r : ℕ) (j : Fin 4) (i : ℕ) : ℤ := nd r i (6 + 2 * j)
def bil (t l : ℝ) (a b c d : ℝ) : ℝ := (1 - l) * ((1 - t) * a + t * b) + l * ((1 - t) * c + t * d)

theorem cell_bd {G : Par} (H : POK G) {r0 r1 k i : ℕ} (hk : k < G.K) (hi : i < G.m) (R0 : RowOK G r0 k) (R1 : RowOK G r1 (k + 1)) (h0 : levelOK G r0 k = true)
    (h1 : levelOK G r1 (k + 1) = true) (h : strip G r0 r1 = true) {t l : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (l0 : 0 ≤ l) (l1 : l ≤ 1) (j : Fin 4) :
    ff G j (i + t) ((k + l) * ur G) * 2 ^ 16 ≤ bil t l (tU r0 j i) (tU r0 j (i + 1)) (tU r1 j i) (tU r1 j (i + 1)) ∧
    bil t l (tL r0 j i) (tL r0 j (i + 1)) (tL r1 j i) (tL r1 j (i + 1)) ≤ ff G j (i + t) ((k + l) * ur G) * 2 ^ 16 := by
  obtain ⟨eu, el, s1, s2, a1, a2, a3, a4, b1, b2, b3, b4⟩ := strip_bd H hk hi R0 R1 h (b := i + t) (by linarith) (by linarith) l0 l1 j
  obtain ⟨-, c1, c2⟩ := level_bd H hk.le hi R0 h0 t0 t1 j
  obtain ⟨-, d1, d2⟩ := level_bd H (Nat.succ_le_of_lt hk) hi R1 h1 t0 t1 j
  have f1 := R0.F i hi.le j
  have f2 := R0.F (i + 1) hi j
  have f3 := R1.F i hi.le j
  have f4 := R1.F (i + 1) hi j
  push_cast at f2 f3 f4 d1 d2
  change |ff G j i (k * ur G) * 2 ^ 30 - _| ≤ _ at f1
  change |ff G j (i + 1) (k * ur G) * 2 ^ 30 - _| ≤ _ at f2
  change |ff G j i ((k + 1) * ur G) * 2 ^ 30 - _| ≤ _ at f3
  change |ff G j (i + 1) ((k + 1) * ur G) * 2 ^ 30 - _| ≤ _ at f4
  have es : ∀ r n, ((su r n i (1 + j) (2 * j) : ℤ) : ℝ) = (tU r j n : ℝ) * 16384 - ((nd r n (1 + j) : ℝ) + 1024) - nd r i (13 + 2 * j) := fun r n => by
    show (((nd r n (5 + 2 * j) * 16384 - (nd r n (1 + j) + 1024)) - nd r i (13 + 2 * j) : ℤ) : ℝ) = _
    unfold tU; push_cast; ring
  have el' : ∀ r n, ((sl r n i (1 + j) (2 * j + 1) : ℤ) : ℝ) = (nd r n (1 + j) : ℝ) - 1024 - (tL r j n : ℝ) * 16384 - nd r i (14 + 2 * j) := fun r n => by
    have x1 : 6 + 2 * (j : ℕ) = Nat.add 5 (2 * j + 1) := by show _ = 5 + (2 * (j : ℕ) + 1); ring
    have x2 : 14 + 2 * (j : ℕ) = Nat.add 13 (2 * j + 1) := by show _ = 13 + (2 * (j : ℕ) + 1); ring
    unfold tL
    rw [x1, x2]
    show ((((nd r n (1 + j) - 1024) - nd r n (Nat.add 5 (2 * j + 1)) * 16384) - nd r i (Nat.add 13 (2 * j + 1)) : ℤ) : ℝ) = _
    push_cast; ring
  rw [es] at a1 a2 a3 a4
  rw [el'] at b1 b2 b3 b4
  rw [abs_le] at f1 f2 f3 f4
  unfold bil
  have w1 : 0 ≤ (1 - l) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have w2 : 0 ≤ (1 - l) * t := mul_nonneg (by linarith) t0
  have w3 : 0 ≤ l * (1 - t) := mul_nonneg l0 (by linarith)
  have w4 : 0 ≤ l * t := mul_nonneg l0 t0
  have c1' := mul_le_mul_of_nonneg_left c1 (by linarith : (0 : ℝ) ≤ 1 - l)
  have c2' := mul_le_mul_of_nonneg_left c2 (by linarith : (0 : ℝ) ≤ 1 - l)
  have d1' := mul_le_mul_of_nonneg_left d1 l0
  have d2' := mul_le_mul_of_nonneg_left d2 l0
  generalize ff G j (↑i + t) ((↑k + l) * ur G) = X at *
  generalize ff G j (↑i + t) (↑k * ur G) = X0 at *
  generalize ff G j (↑i + t) ((↑k + 1) * ur G) = X1 at *
  generalize ff G j ↑i (↑k * ur G) = A at *
  generalize ff G j (↑i + 1) (↑k * ur G) = B at *
  generalize ff G j ↑i ((↑k + 1) * ur G) = C at *
  generalize ff G j (↑i + 1) ((↑k + 1) * ur G) = D at *
  constructor
  · have g1 : A * 2 ^ 30 + (nd r0 i (13 + 2 * j) : ℝ) + eu ≤ tU r0 j i * 16384 := by linarith [f1.2]
    have g2 : B * 2 ^ 30 + (nd r0 i (13 + 2 * j) : ℝ) + eu ≤ tU r0 j (i + 1) * 16384 := by linarith [f2.2]
    have g3 : C * 2 ^ 30 + (nd r1 i (13 + 2 * j) : ℝ) + eu ≤ tU r1 j i * 16384 := by linarith [f3.2]
    have g4 : D * 2 ^ 30 + (nd r1 i (13 + 2 * j) : ℝ) + eu ≤ tU r1 j (i + 1) * 16384 := by linarith [f4.2]
    have q1 := mul_le_mul_of_nonneg_left g1 w1
    have q2 := mul_le_mul_of_nonneg_left g2 w2
    have q3 := mul_le_mul_of_nonneg_left g3 w3
    have q4 := mul_le_mul_of_nonneg_left g4 w4
    linarith
  · have g1 : tL r0 j i * 16384 ≤ A * 2 ^ 30 - (nd r0 i (14 + 2 * j) : ℝ) - el := by linarith [f1.1]
    have g2 : tL r0 j (i + 1) * 16384 ≤ B * 2 ^ 30 - (nd r0 i (14 + 2 * j) : ℝ) - el := by linarith [f2.1]
    have g3 : tL r1 j i * 16384 ≤ C * 2 ^ 30 - (nd r1 i (14 + 2 * j) : ℝ) - el := by linarith [f3.1]
    have g4 : tL r1 j (i + 1) * 16384 ≤ D * 2 ^ 30 - (nd r1 i (14 + 2 * j) : ℝ) - el := by linarith [f4.1]
    have q1 := mul_le_mul_of_nonneg_left g1 w1
    have q2 := mul_le_mul_of_nonneg_left g2 w2
    have q3 := mul_le_mul_of_nonneg_left g3 w3
    have q4 := mul_le_mul_of_nonneg_left g4 w4
    linarith
end Tammes.FaceK

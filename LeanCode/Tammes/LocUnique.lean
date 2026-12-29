import Tammes.LocSound
import Tammes.LocPlace
import Tammes.LocInst

/-! # Local uniqueness, part 8: the theorem

`Inst.unique`: when the three checks of `Tammes/LocInst.lean` are true, a configuration with inner products at most `c` in the neighbourhood of the reference is
congruent to the reference. -/

noncomputable section
namespace Tammes.Loc.K
open Real
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- numbering by natural numbers -/
def ex (Z : Fin N → V) (i : ℕ) : V := if h : i < N then Z ⟨i, h⟩ else EuclideanSpace.single 0 1

theorem ex_val (Z : Fin N → V) (i : Fin N) : ex Z i = Z i := dif_pos i.2

theorem ex_unit {Z : Fin N → V} (h : ∀ i, ‖Z i‖ = 1) (i : ℕ) : ‖ex Z i‖ = 1 := by
  unfold ex; split
  · exact h _
  · simp

theorem coord_le {z : V} (h : ‖z‖ = 1) (m : Fin 3) : |z m| ≤ 1 := by
  have := PiLp.norm_apply_le z m
  rwa [h] at this

theorem has_iff {i j : ℕ} : ∀ {l : List (ℕ × ℕ)}, has i j l = true ↔ (i, j) ∈ l ∨ (j, i) ∈ l
  | [] => by simp [has]
  | e :: l => by
    unfold has
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, has_iff (l := l), List.mem_cons, Prod.ext_iff]
    constructor
    · rintro ((⟨a, b⟩ | ⟨a, b⟩) | a | a)
      · exact Or.inl (Or.inl ⟨a.symm, b.symm⟩)
      · exact Or.inr (Or.inl ⟨a.symm, b.symm⟩)
      · exact Or.inl (Or.inr a)
      · exact Or.inr (Or.inr a)
    · rintro ((⟨a, b⟩ | a) | (⟨a, b⟩ | a))
      · exact Or.inl (Or.inl ⟨a.symm, b.symm⟩)
      · exact Or.inr (Or.inl a)
      · exact Or.inl (Or.inr ⟨a.symm, b.symm⟩)
      · exact Or.inr (Or.inr a)

theorem has_comm (i j : ℕ) (l : List (ℕ × ℕ)) : has i j l = has j i l := by
  rw [Bool.eq_iff_iff, has_iff, has_iff, or_comm]

/-- one coordinate: a product of two numbers close to the table -/
theorem mul_near {a b s t : ℝ} (ha : |a - s| ≤ 1 / 10 ^ 11) (hb : |b - t| ≤ 1 / 10 ^ 11) (a1 : |a| ≤ 1) (b1 : |b| ≤ 1) : |a * b - s * t| ≤ 20001 / 10 ^ 15 := by
  have ht : |t| ≤ 1 + 1 / 10 ^ 11 := by
    have := abs_sub_abs_le_abs_sub t b
    rw [abs_sub_comm] at this; linarith
  have e : a * b - s * t = a * (b - t) + (a - s) * t := by ring
  rw [e]
  calc _ ≤ |a * (b - t)| + |(a - s) * t| := abs_add_le _ _
    _ ≤ 1 * (1 / 10 ^ 11) + 1 / 10 ^ 11 * (1 + 1 / 10 ^ 11) := by
      rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul a1 hb (abs_nonneg _) zero_le_one) (mul_le_mul ha ht (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

theorem mul_near3 {a b c s t r : ℝ} (ha : |a - s| ≤ 1 / 10 ^ 11) (hb : |b - t| ≤ 1 / 10 ^ 11) (hc : |c - r| ≤ 1 / 10 ^ 11) (a1 : |a| ≤ 1) (b1 : |b| ≤ 1) (c1 : |c| ≤ 1) :
    |a * (b * c) - s * (t * r)| ≤ 30003 / 10 ^ 15 := by
  have h := mul_near hb hc b1 c1
  have hs : |s| ≤ 1 + 1 / 10 ^ 11 := by
    have := abs_sub_abs_le_abs_sub s a
    rw [abs_sub_comm] at this; linarith
  have bc : |b * c| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ b1 (abs_nonneg _) c1
  have e : a * (b * c) - s * (t * r) = (a - s) * (b * c) + s * (b * c - t * r) := by ring
  rw [e]
  calc _ ≤ |(a - s) * (b * c)| + |s * (b * c - t * r)| := abs_add_le _ _
    _ ≤ 1 / 10 ^ 11 * 1 + (1 + 1 / 10 ^ 11) * (20001 / 10 ^ 15) := by
      rw [abs_mul (a - s), abs_mul s]; exact add_le_add (mul_le_mul ha bc (abs_nonneg _) (by norm_num)) (mul_le_mul hs h (abs_nonneg _) (by norm_num))
    _ ≤ _ := by norm_num

/-- `X` is close to the table `T` -/
def NearT (T : List (List Int)) (X : Fin N → V) : Prop := ∀ (i : Fin N) (m : Fin 3), |X i m - (co T i m : ℝ) / 10 ^ 12| ≤ 1 / 10 ^ 11

theorem gr_sound {T : List (List Int)} {X : Fin N → V} (h : NearT T X) (hX : ∀ i, ‖X i‖ = 1) (i j : Fin N) :
    |⟪X i, X j⟫ - (gr T i j : ℝ) / 10 ^ 24| ≤ 61 / 10 ^ 12 := by
  have p (m : Fin 3) := mul_near (h i m) (h j m) (coord_le (hX i) m) (coord_le (hX j) m)
  have p0 := abs_le.mp (p 0)
  have p1 := abs_le.mp (p 1)
  have p2 := abs_le.mp (p 2)
  rw [inner3]
  unfold gr
  push_cast
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at p0 p1 p2
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2]

theorem dt_sound {T : List (List Int)} {X : Fin N → V} (h : NearT T X) (hX : ∀ i, ‖X i‖ = 1) (i j k : Fin N) (ok : lt gap (dt T i j k) = true) :
    0 < det3 (X i) (X j) (X k) := by
  have p (a b c : Fin 3) := abs_le.mp (mul_near3 (h i a) (h j b) (h k c) (coord_le (hX i) a) (coord_le (hX j) b) (coord_le (hX k) c))
  rw [lt_iff] at ok
  unfold gap e12 at ok
  have ok' : (200000000000000 * 1000000000000 : ℝ) < dt T i j k := by exact_mod_cast ok
  unfold dt at ok'
  push_cast at ok'
  have a1 := p 0 1 2
  have a2 := p 0 2 1
  have a3 := p 1 0 2
  have a4 := p 1 2 0
  have a5 := p 2 0 1
  have a6 := p 2 1 0
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at a1 a2 a3 a4 a5 a6
  unfold det3
  linarith [a1.1, a2.2, a3.2, a4.1, a5.1, a6.2]

/-- the vertices that are placed -/
theorem place_sound {R : List N3} {P : ℕ → Prop} (hR : ∀ g ∈ R, P g.1 → P g.2.1 → P g.2.2) : ∀ (l : List N3) (S : List ℕ), (∀ i ∈ S, P i) → ∀ i ∈ Inst.place R l S, P i
  | [], S, h => h
  | f :: l, S, h => by
    unfold Inst.place
    split
    · next ok =>
      simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at ok
      refine place_sound hR l _ fun i hi => ?_
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hR f ok.2 (h _ ok.1.1) (h _ ok.1.2)
      · exact h i hi
    · intro i hi; simp at hi

theorem arc_eq (x0 : ℕ) : ∀ (x : ℕ) (l : List ℕ), Inst.arc x0 x l = arcs x0 x l
  | _, [] => rfl
  | _, y :: l => by unfold Inst.arc arcs; rw [arc_eq x0 y l]

theorem near_sound {T : List (List Int)} {X : Fin N → V} (h : NearT T X) (hX : ∀ i, ‖X i‖ = 1) (i j : Fin N) {x : Iv} (ok : nearOk T i j x = true) : In x ⟪X i, X j⟫ := by
  have g := abs_le.mp (gr_sound h hX i j)
  unfold nearOk e12 sc at ok
  simp only [Bool.and_eq_true, le_iff] at ok
  have a : (x.lo : ℝ) * (1000000000000 * 1000000000000) ≤ (gr T i j - 61 * 1000000000000) * 4294967296 := by exact_mod_cast ok.1
  have b : ((gr T i j : ℝ) + 61 * 1000000000000) * 4294967296 ≤ x.hi * (1000000000000 * 1000000000000) := by exact_mod_cast ok.2
  unfold In u
  constructor <;> linarith [g.1, g.2]

theorem shift_sound {p q : ℕ} (hq : 0 < q) {k : Bool} {d : Iv} (ok : shiftOk p q k d = true) {r : ℝ} (h : |r| ≤ (p:ℝ) / q + 61 / 10 ^ 12) (hk : k = true → r ≤ 0) : In d r := by
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have g := abs_le.mp h
  have e : ((p:ℝ) / q + 61 / 10 ^ 12) * (q * 1000000000000) = p * 1000000000000 + 61 * q := by field_simp; ring
  unfold shiftOk e12 sc at ok
  rw [Bool.and_eq_true, le_iff] at ok
  have a : (d.lo : ℝ) * (q * 1000000000000) ≤ -(p * 1000000000000 + 61 * q) * 4294967296 := by exact_mod_cast ok.1
  have w : (0:ℝ) < q * 1000000000000 := by positivity
  unfold In u
  constructor
  · refine le_of_mul_le_mul_right ?_ w
    refine a.trans ?_
    rw [← e]
    nlinarith [mul_le_mul_of_nonneg_right g.1 w.le]
  · have ok2 := ok.2
    cases k with
    | true =>
      rw [le_iff] at ok2
      have : (0:ℝ) ≤ d.hi := by exact_mod_cast ok2
      have := hk rfl
      nlinarith
    | false =>
      rw [le_iff] at ok2
      have b : ((p:ℝ) * 1000000000000 + 61 * q) * 4294967296 ≤ d.hi * (q * 1000000000000) := by exact_mod_cast ok2
      refine le_of_mul_le_mul_right (le_trans ?_ b) w
      rw [← e]
      nlinarith [mul_le_mul_of_nonneg_right g.2 w.le]

/-- what is known about the products of `Y` on the edges `A` -/
def Inst.Kn (D : Inst) (Y : Fin D.N → V) (A : List (ℕ × ℕ)) : Prop :=
  ∀ i j, has i j A = true → ∃ a b : Fin D.N, (a : ℕ) = i ∧ (b : ℕ) = j ∧ |⟪Y a, Y b⟫ - (gr D.T i j : ℝ) / 10 ^ 24| ≤ (D.size i j : ℝ) / D.q

theorem gr_comm (T : List (List Int)) (i j : ℕ) : gr T i j = gr T j i := by unfold gr; ring
theorem Inst.size_comm (D : Inst) (i j : ℕ) : D.size i j = D.size j i := by unfold Inst.size; rw [has_comm]

theorem Inst.Kn.of_list {D : Inst} {Y : Fin D.N → V} {A : List (Fin D.N × Fin D.N)} (h : ∀ e ∈ A, |⟪Y e.1, Y e.2⟫ - (gr D.T e.1 e.2 : ℝ) / 10 ^ 24| ≤ (D.size e.1 e.2 : ℝ) / D.q) :
    D.Kn Y (A.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) := by
  intro i j k
  rw [has_iff] at k
  rcases k with k | k <;> obtain ⟨e, he, hh⟩ := List.mem_map.mp k <;> rw [Prod.ext_iff] at hh <;> obtain ⟨rfl, rfl⟩ := hh
  · exact ⟨_, _, rfl, rfl, h e he⟩
  · refine ⟨_, _, rfl, rfl, ?_⟩
    have := h e he
    rw [real_inner_comm, gr_comm, D.size_comm] at this
    exact this

/-- the contacts are not larger than in the reference -/
theorem con_le {D : Inst} {c : ℝ} {X Y : Fin D.N → V} (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j) (hY : Sep c Y) (a b : Fin D.N)
    (h : has a b D.C = true) : ⟪Y a, Y b⟫ ≤ ⟪X a, X b⟫ := by
  rcases has_iff.mp h with h | h
  · obtain ⟨e, ne⟩ := hC _ _ h
    rw [e]; exact hY.2 _ _ ne
  · obtain ⟨e, ne⟩ := hC _ _ h
    rw [real_inner_comm] at e
    rw [e]; exact hY.2 _ _ ne.symm

theorem side_sound {D : Inst} (q0 : 0 < D.q) {c : ℝ} {X Y : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X)
    (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j) (hY : Sep c Y) {A : List (ℕ × ℕ)} (K : D.Kn Y A) {i j : ℕ} {x d : Iv} {k : Bool}
    (h : D.sideA A i j x d k = true) :
    In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = has i j D.C ∧ has i j A = true := by
  simp only [Inst.sideA, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hh, hk⟩, a⟩, b⟩ := h
  obtain ⟨a', b', rfl, rfl, w⟩ := K i j hh
  unfold Loc.K.del ip
  rw [ex_val, ex_val, ex_val, ex_val]
  refine ⟨near_sound hT hX a' b' a, shift_sound q0 b ?_ fun e => ?_, hk, hh⟩
  · have g := abs_le.mp (gr_sound hT hX a' b')
    have w' := abs_le.mp w
    exact abs_le.mpr ⟨by linarith [g.1, g.2, w'.1, w'.2], by linarith [g.1, g.2, w'.1, w'.2]⟩
  · exact sub_nonpos.mpr (con_le hC hY a' b' (by rw [← hk]; exact e))

/-- **The map from the checks.** `E`, `M`: edges and faces; `T`: the table (unit `10⁻¹²`); `C`: contacts of the reference. -/
theorem Inst.map (D : Inst) (h1 : D.ok1 = true) (h2 : D.ok2 = true) (h3 : D.ok3 = true)
    {M : List (Triple D.N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {c : ℝ} {X : Fin D.N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) (hC : ∀ i j : Fin D.N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j)
    {Y : Fin D.N → V} (hY : Sep c Y) (mE : D.Kn Y D.E) {s : ℝ} (hs : s = 1 ∨ s = -1) (n2 : ∀ f ∈ M, 0 < s * det3 (Y f.1) (Y f.2.1) (Y f.2.2)) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, Y i = R (X i) := by
  simp only [Inst.ok1, Inst.ok2, Inst.ok3, Bool.and_eq_true, all_iff, Nat.blt_eq, Nat.ble_eq] at h1 h2 h3
  obtain ⟨⟨⟨⟨n0, q0⟩, cor⟩, own⟩, tw⟩ := h2
  obtain ⟨⟨⟨⟨⟨perm, chains⟩, short⟩, pos⟩, f0⟩, cov⟩ := h3
  have mM (f : N3) (h : f ∈ D.M) : ∃ g ∈ M, f = ((g.1 : ℕ), (g.2.1 : ℕ), (g.2.2 : ℕ)) := by
    rw [← hM] at h
    obtain ⟨g, hg, e⟩ := List.mem_map.mp h
    exact ⟨g, hg, e.symm⟩
  have oX : ∀ f ∈ M, 0 < (1:ℝ) * det3 (X f.1) (X f.2.1) (X f.2.2) := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have q := pos _ m
    dsimp only at q
    rw [one_mul]
    exact dt_sound (T := D.T) hT hX f.1 f.2.1 f.2.2 q
  let Con (i j : ℕ) : Bool := has i j D.C && has i j D.E
  have side (i j : ℕ) (x d : Iv) (k : Bool) (h : D.side i j x d k = true) :
      In x (ip (ex X) i j) ∧ In d (Loc.K.del (ex X) (ex Y) i j) ∧ k = Con i j := by
    obtain ⟨a, b, e, f⟩ := side_sound q0 hX hT hC hY mE h
    exact ⟨a, b, by simp only [Con, f, Bool.and_true]; exact e⟩
  have cv (k : Cor) (h : D.corOk k = true) : Val Con (ex X) (ex Y) k ∧ cornerOk k = true ∧ (D.loose.elem (tri k) = false → wideOk k = true) := by
    simp only [Inst.corOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, w⟩ := h
    have a' := side _ _ _ _ _ a
    have b' := side _ _ _ _ _ b
    have c' := side _ _ _ _ _ c
    exact ⟨⟨a'.1, b'.1, c'.1, a'.2.1, b'.2.1, c'.2.1, a'.2.2, b'.2.2, c'.2.2⟩, d, fun lo => by
      have lo' : D.loose.elem (k.a, k.b, k.c) = false := lo
      rw [lo', Bool.or_false] at w; exact w⟩
  have ck : Checks D.m D.n D.rows D.corners D.M D.chains (fun f => D.loose.elem f) := by
    refine ⟨n0, h1, fun e he => ⟨(cv _ (cor e he).1).2.1, (cv _ (cor e he).2).2.1⟩,
      fun e he => ⟨(cv _ (cor e he).1).2.2, (cv _ (cor e he).2).2.2⟩, own, tw, List.isPerm_iff.mp perm, ?_, fun c hc => by have := short c hc; rw [arc_eq] at this; exact this⟩
    have := List.isPerm_iff.mp chains
    simp only [arc_eq] at this
    exact this
  have sgn {Z : Fin D.N → V} {t : ℝ} (h : ∀ f ∈ M, 0 < t * det3 (Z f.1) (Z f.2.1) (Z f.2.2)) :
      ∀ f ∈ D.M, 0 < t * det3 (ex Z f.1) (ex Z f.2.1) (ex Z f.2.2) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mM f hf
    simp only [ex_val]
    exact h g hg
  have pr : Pair Con (ex X) (ex Y) D.corners D.M := by
    refine ⟨ex_unit hX, ex_unit hY.1, ⟨1, Or.inl rfl, sgn oX⟩, ⟨s, hs, sgn n2⟩, fun e he => ⟨(cv _ (cor e he).1).1, (cv _ (cor e he).2).1⟩,
      fun i j => by simp only [Con]; rw [has_comm i j, has_comm i j], fun i j h => ?_⟩
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b, rfl, rfl, _⟩ := mE i j h.2
    unfold Loc.K.del ip
    rw [ex_val, ex_val, ex_val, ex_val]
    exact sub_nonpos.mpr (con_le hC hY a b h.1)
  have eq := ck.equal pr
  have eqr : ∀ g ∈ D.M.flatMap rot3, ip (ex Y) g.2.1 g.2.2 = ip (ex X) g.2.1 g.2.2 := by
    intro g hg
    obtain ⟨e, he, h⟩ := List.mem_flatMap.mp (ck.perm.symm.subset hg)
    have w := eq e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact w
    · have t := tw e he
      unfold K.twin at t
      simp only [Bool.and_eq_true, Nat.beq_eq] at t
      show ip (ex Y) e.c2.b e.c2.c = ip (ex X) e.c2.b e.c2.c
      rw [t.1.1, t.1.2, ip_comm (ex Y), ip_comm (ex X)]
      exact w
  have ip_val (Z : Fin D.N → V) (a b : Fin D.N) : ip (ex Z) a b = ⟪Z a, Z b⟫ := by unfold ip; rw [ex_val, ex_val]
  have eqf : ∀ f ∈ M, ⟪Y f.1, Y f.2.1⟫ = ⟪X f.1, X f.2.1⟫ ∧ ⟪Y f.2.1, Y f.2.2⟫ = ⟪X f.2.1, X f.2.2⟫ ∧ ⟪Y f.2.2, Y f.1⟫ = ⟪X f.2.2, X f.1⟫ := by
    intro f hf
    have m : ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) ∈ D.M := hM ▸ List.mem_map.mpr ⟨f, hf, rfl⟩
    have r (g : T3) (h : g ∈ rot3 ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) := eqr g (List.mem_flatMap.mpr ⟨_, m, h⟩)
    have a1 := r ((f.2.2 : ℕ), (f.1 : ℕ), (f.2.1 : ℕ)) (by simp [rot3])
    have a2 := r ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ)) (by simp [rot3])
    have a3 := r ((f.2.1 : ℕ), (f.2.2 : ℕ), (f.1 : ℕ)) (by simp [rot3])
    simp only [ip_val] at a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨g0, hg0, e0⟩ := mM D.f0 (by simpa using f0)
  refine map_of_edges hX hY.1 (Or.inl rfl) oX n2 eqf hg0 fun P p1 p2 p3 step i => ?_
  let P' (i : ℕ) : Prop := ∀ h : i < D.N, P ⟨i, h⟩
  have hR : ∀ g ∈ D.M.flatMap Inst.rot, P' g.1 → P' g.2.1 → P' g.2.2 := by
    intro g hg q1 q2
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hg
    obtain ⟨f', hf', rfl⟩ := mM f hf
    have st := step f' hf'
    simp only [Inst.rot, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact fun _ => st f' (by simp [rots]) (q1 f'.1.2) (q2 f'.2.1.2)
    · exact fun _ => st (f'.2.1, f'.2.2, f'.1) (by simp [rots]) (q1 f'.2.1.2) (q2 f'.2.2.2)
    · exact fun _ => st (f'.2.2, f'.1, f'.2.1) (by simp [rots]) (q1 f'.2.2.2) (q2 f'.1.2)
  have fin := place_sound (P := P') hR D.order [D.f0.1, D.f0.2.1, D.f0.2.2] fun i hi => by
    rw [e0] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl
    · exact fun _ => p1
    · exact fun _ => p2
    · exact fun _ => p3
  exact fin i (by simpa using cov i (List.mem_range.mpr i.2)) i.2

/-- **Local uniqueness from the checks.** -/
theorem Inst.unique (D : Inst) (h1 : D.ok1 = true) (h2 : D.ok2 = true) (h3 : D.ok3 = true) (hN : D.N = N)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M)
    {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (gr D.T i j : ℝ) / 10 ^ 24) {del : ℝ} (hdel : del = (D.p : ℝ) / D.q)
    {c : ℝ} {X : Fin N → V} (hX : ∀ i, ‖X i‖ = 1) (hT : NearT D.T X) (hC : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → ⟪X i, X j⟫ = c ∧ i ≠ j)
    (hD : D.Dg = [] := by rfl) : SUnique c X E M p del := by
  subst hN
  intro Y hY near
  obtain ⟨n1, s, hs, n2⟩ := near
  obtain ⟨R, h⟩ := D.map h1 h2 h3 hM hX hT hC hY (by
    rw [← hE]
    refine Inst.Kn.of_list fun e he => ?_
    have : D.size e.1 e.2 = D.p := by unfold Inst.size; rw [hD]; rfl
    rw [← hp, this, ← hdel]
    exact n1 e he) hs n2
  exact ⟨R, Equiv.refl _, h⟩

end Tammes.Loc.K

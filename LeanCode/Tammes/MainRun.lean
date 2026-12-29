import Tammes.CertBox

/-! # Chains of boxes: symmetries and steps

`run_sound`: if every accepted certificate excludes its box, an accepted list of steps leads from the box `X` to the box `X'`: points that realise the triangulation in
the box `X` realise it, in another numbering, in the box `X'`. A symmetry of the triangulation that leaves the box unchanged gives such another numbering; for a
reflection the mirror image of the triangulation is used. Everything for arbitrary `N`. -/

noncomputable section
namespace Tammes.CertK
open FaceK (force and2)
open Hull27
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- `Y` realises the triples `t` in the numbering `s` with coordinates in the box `X` -/
def Rz (c0 : ℝ) (t : List (Triple N)) (X : ℕ) (Y : Fin N → V) (s : Equiv.Perm (Fin N)) : Prop :=
  ∃ (T : Atlas N) (R g : Fin N → Fin N → ℝ), T.Regular ∧ Metric T c0 Y R g ∧ Shows T s t ∧ InX c0 t X (Y ∘ s)

/-! ### Sides of triples and their symmetries -/
/-- the sides -/
abbrev darts (t : List (Triple N)) : List (Fin N × Fin N) := t.flatMap fun f => [(f.1, f.2.1), (f.2.1, f.2.2), (f.2.2, f.1)]
theorem mem_darts {t : List (Triple N)} {a b : Fin N} :
    (a, b) ∈ darts t ↔ ∃ f ∈ t, (a = f.1 ∧ b = f.2.1) ∨ (a = f.2.1 ∧ b = f.2.2) ∨ (a = f.2.2 ∧ b = f.1) := by
  simp only [darts, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
/-- `x y z` is one of the triples up to rotation -/
def HasT (t : List (Triple N)) (x y z : Fin N) : Prop := (x, y, z) ∈ t ∨ (y, z, x) ∈ t ∨ (z, x, y) ∈ t
theorem HasT.dart {t : List (Triple N)} {x y z : Fin N} (h : HasT t x y z) : (x, y) ∈ darts t ∧ (y, z) ∈ darts t ∧ (z, x) ∈ darts t := by
  simp only [mem_darts]
  rcases h with h | h | h
  · exact ⟨⟨_, h, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨_, h, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
  · exact ⟨⟨_, h, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩, ⟨_, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  · exact ⟨⟨_, h, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨_, h, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩⟩
theorem HasT.tri {t : List (Triple N)} {x y z : Fin N} {T : Atlas N} {s : Equiv.Perm (Fin N)} (S : Shows T s t) (h : HasT t x y z) :
    T.Tri (s x) (s y) (s z) := by
  rcases h with h | h | h
  · exact S.tri _ h
  · exact (S.tri _ h).rot.rot
  · exact (S.tri _ h).rot

theorem _root_.Tammes.Shows.dart_iff {t : List (Triple N)} {T : Atlas N} {s : Equiv.Perm (Fin N)} (S : Shows T s t) {a b : Fin N} : (a, b) ∈ darts t ↔ T.edge (s a) (s b) := by
  constructor
  · intro h
    obtain ⟨f, hf, h⟩ := mem_darts.mp h
    have := S.tri f hf
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this.xu
    · exact this.uy
    · exact this.yx
  · intro h
    have := S.all _ _ h
    rw [s.symm_apply_apply, s.symm_apply_apply] at this
    exact List.count_pos_iff.mp (by rw [this]; norm_num)
theorem _root_.Tammes.Shows.dart_nodup {t : List (Triple N)} {T : Atlas N} {s : Equiv.Perm (Fin N)} (S : Shows T s t) : (darts t).Nodup := by
  rw [List.nodup_iff_count_le_one]
  rintro ⟨a, b⟩
  by_cases h : (a, b) ∈ darts t
  · have := S.all _ _ (S.dart_iff.mp h)
    rw [s.symm_apply_apply, s.symm_apply_apply] at this
    exact this.le
  · rw [List.count_eq_zero_of_not_mem h]; norm_num

/-- the permutation `P` maps triples to triples, all with the same or all with the opposite orientation -/
def IsAut (t : List (Triple N)) (P : Equiv.Perm (Fin N)) : Prop :=
  (∀ f ∈ t, HasT t (P f.1) (P f.2.1) (P f.2.2)) ∨ (∀ f ∈ t, HasT t (P f.2.1) (P f.1) (P f.2.2))

theorem IsAut.dart {t : List (Triple N)} {T : Atlas N} {s P : Equiv.Perm (Fin N)} (r : T.Regular) (S : Shows T s t) (h : IsAut t P) {a b : Fin N}
    (hd : (a, b) ∈ darts t) : (P a, P b) ∈ darts t := by
  have rv : ∀ {a b}, (a, b) ∈ darts t → (b, a) ∈ darts t := fun h => S.dart_iff.mpr (r.rev (S.dart_iff.mp h))
  obtain ⟨f, hf, hd⟩ := mem_darts.mp hd
  rcases h with h | h
  · obtain ⟨h1, h2, h3⟩ := (h f hf).dart
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · obtain ⟨h1, h2, h3⟩ := (h f hf).dart
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact rv h1
    · exact rv h3
    · exact rv h2

theorem IsAut.dart_symm {t : List (Triple N)} {T : Atlas N} {s P : Equiv.Perm (Fin N)} (r : T.Regular) (S : Shows T s t) (h : IsAut t P) {a b : Fin N}
    (hd : (a, b) ∈ darts t) : (P.symm a, P.symm b) ∈ darts t := by
  classical
  let φ : Fin N × Fin N → Fin N × Fin N := fun d => (P d.1, P d.2)
  have inj : Function.Injective φ := fun d e k => Prod.ext (P.injective (congrArg Prod.fst k)) (P.injective (congrArg Prod.snd k))
  have sub : (darts t).toFinset.image φ ⊆ (darts t).toFinset := by
    intro d hd
    obtain ⟨⟨a', b'⟩, k, rfl⟩ := Finset.mem_image.mp hd
    exact List.mem_toFinset.mpr (h.dart r S (List.mem_toFinset.mp k))
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [Finset.card_image_of_injective _ inj])
  have : (a, b) ∈ (darts t).toFinset.image φ := by rw [eq]; exact List.mem_toFinset.mpr hd
  obtain ⟨⟨c, d⟩, hc, e⟩ := Finset.mem_image.mp this
  have e1 : P c = a := congrArg Prod.fst e
  have e2 : P d = b := congrArg Prod.snd e
  rw [← e1, ← e2, P.symm_apply_apply, P.symm_apply_apply]
  exact List.mem_toFinset.mp hc

/-- The triangulation or its mirror image in the numbering changed by a symmetry -/
theorem IsAut.shows {t : List (Triple N)} {T : Atlas N} {s P : Equiv.Perm (Fin N)} (r : T.Regular) (S : Shows T s t) (h : IsAut t P) :
    Shows T (P.trans s) t ∨ Shows T.flip (P.trans s) t := by
  have all : ∀ x u, T.edge x u → (darts t).count ((P.trans s).symm x, (P.trans s).symm u) = 1 := by
    intro x u e
    refine List.count_eq_one_of_mem S.dart_nodup (h.dart_symm r S ?_)
    rw [S.dart_iff, s.apply_symm_apply, s.apply_symm_apply]; exact e
  rcases id h with k | k
  · exact Or.inl ⟨fun f hf => HasT.tri (s := s) S (k f hf), all⟩
  · exact Or.inr ⟨fun f hf => (HasT.tri (s := s) S (k f hf)).flip, fun x u e => all x u (r.rev e)⟩

/-! ### Fields of a box -/
theorem ix_comm (u v : ℕ) : ix u v = ix v u := by
  have e : ∀ u v, ix u v = if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v := by
    intro u v; unfold ix
    by_cases c : u < v
    · have : Nat.blt u v = true := by simpa using c
      rw [this, if_pos c]; rfl
    · have : Nat.blt u v = false := Bool.eq_false_iff.mpr fun k => c (by simpa using k)
      rw [this, if_neg c]; rfl
  rw [e, e]
  rcases Nat.lt_trichotomy u v with c | rfl | c
  · rw [if_pos c, if_neg (by omega)]
  · rfl
  · rw [if_neg (by omega), if_pos c]
theorem ix_lt {u v : ℕ} (h : u < v) : ix u v = v * (v - 1) / 2 + u := by
  have : Nat.blt u v = true := by simpa using h
  unfold ix; rw [this]; rfl
theorem tri_step (v : ℕ) (h : 0 < v) : (v + 1) * v / 2 = v * (v - 1) / 2 + v := by
  obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
  rw [show (k + 1 + 1) * (k + 1) = (k + 1) * (k + 1 - 1) + (k + 1) * 2 by rw [Nat.add_sub_cancel]; ring, Nat.add_mul_div_right _ _ (by norm_num)]
theorem tri_mono {v w : ℕ} (h : v < w) (h0 : 0 < v) : v * (v - 1) / 2 + v ≤ w * (w - 1) / 2 := by
  rw [← tri_step v h0]
  exact Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
theorem ix_inj_lt {u v a b : ℕ} (h : u < v) (h' : a < b) (e : ix u v = ix a b) : u = a ∧ v = b := by
  rw [ix_lt h, ix_lt h'] at e
  rcases Nat.lt_trichotomy v b with c | rfl | c
  · have := tri_mono c (by omega); omega
  · exact ⟨by omega, rfl⟩
  · have := tri_mono c (by omega); omega
theorem ix_inj {u v a b : ℕ} (h : u ≠ v) (h' : a ≠ b) (e : ix u v = ix a b) : (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases Nat.lt_or_gt_of_ne h with c | c <;> rcases Nat.lt_or_gt_of_ne h' with d | d
  · exact Or.inl (ix_inj_lt c d e)
  · rw [ix_comm a b] at e; exact Or.inr (ix_inj_lt c d e)
  · rw [ix_comm u v] at e; exact Or.inr (ix_inj_lt c d e).symm
  · rw [ix_comm u v, ix_comm a b] at e; exact Or.inl (ix_inj_lt c d e).symm

theorem fld_put {X j v : ℕ} (i : ℕ) (hv : v < 16777216) : fld (put X j v) i = if i = j then v else fld X i := by
  have e24 : (16777216 : ℕ) = 2 ^ 24 := by norm_num
  have ef : ∀ X i, fld X i = X / 2 ^ (24 * i) % 2 ^ 24 := fun X i => by
    show (X >>> (24 * i)) % 16777216 = _; rw [Nat.shiftRight_eq_div_pow, e24]
  have ep : put X j v = X % 2 ^ (24 * j) + 2 ^ (24 * j) * (v + 2 ^ 24 * (X / 2 ^ (24 * (j + 1)))) := by
    show X % 2 ^ (24 * j) + 2 ^ (24 * j) * (v + 16777216 * (X >>> (24 * (j + 1)))) = _; rw [Nat.shiftRight_eq_div_pow, e24]
  rw [ef, ef, ep]
  rw [e24] at hv
  set q := X / 2 ^ (24 * (j + 1)) with hq
  have m1 : X % 2 ^ (24 * j) < 2 ^ (24 * j) := Nat.mod_lt _ (by positivity)
  rcases Nat.lt_trichotomy i j with c | rfl | c
  · -- below the field `j`
    rw [if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - i - 1, by omega⟩
    have p : (2 : ℕ) ^ (24 * (i + 1 + d)) = 2 ^ (24 * i) * (2 ^ 24 * 2 ^ (24 * d)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    rw [p, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.mod_mul_right_div_self, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_mul_right_mod]
  · rw [if_pos rfl, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt m1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
  · rw [if_neg (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - j - 1, by omega⟩
    have p : (2 : ℕ) ^ (24 * (j + 1 + d)) = 2 ^ (24 * j) * (2 ^ 24 * 2 ^ (24 * d)) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have p' : (2 : ℕ) ^ (24 * (j + 1 + d)) = 2 ^ (24 * (j + 1)) * 2 ^ (24 * d) := by rw [← pow_add]; congr 1; ring
    congr 1
    rw [p, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt m1, zero_add,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hv, zero_add, ← p, p', ← Nat.div_div_eq_div_mul]

/-! ### One edge in a box -/
/-- the coordinate of the edge `a b` lies in the field `f` -/
def E (c0 : ℝ) (y : Fin N → V) (f : ℕ) (a b : Fin N) : Prop := InF f (xc c0 ⟪y a, y b⟫)
theorem E.symm {c0 : ℝ} {y : Fin N → V} {f : ℕ} {a b : Fin N} (h : E c0 y f a b) : E c0 y f b a := by
  unfold E at *; rwa [real_inner_comm]
theorem E.perm {c0 : ℝ} {Y : Fin N → V} {s P : Equiv.Perm (Fin N)} {f : ℕ} {a b : Fin N} (h : E c0 (Y ∘ P.trans s) f a b) : E c0 (Y ∘ s) f (P a) (P b) := by
  unfold E at *; simpa only [Function.comp, Equiv.trans_apply] using h
theorem inX_iff {c0 : ℝ} {t : List (Triple N)} {X : ℕ} {y : Fin N → V} : InX c0 t X y ↔ ∀ a b, (a, b) ∈ darts t → E c0 y (fld X (ix a b)) a b := by
  constructor
  · intro h a b hd
    obtain ⟨f, hf, hd⟩ := mem_darts.mp hd
    obtain ⟨h1, h2, h3⟩ := h f hf
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · intro h f hf
    exact ⟨h _ _ (mem_darts.mpr ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩), h _ _ (mem_darts.mpr ⟨f, hf, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩),
      h _ _ (mem_darts.mpr ⟨f, hf, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)⟩

theorem inX_put {c0 : ℝ} {t : List (Triple N)} {X r : ℕ} {y : Fin N → V} (ne : ∀ a b, (a, b) ∈ darts t → a ≠ b) (h : InX c0 t X y) {u v : Fin N} (huv : u ≠ v)
    (hr : r < 16777216) (k : E c0 y r u v) : InX c0 t (put X (ix u v) r) y := by
  rw [inX_iff] at h ⊢
  intro a b hd
  rw [fld_put _ hr]
  split_ifs with c
  · rcases ix_inj (fun e => ne a b hd (Fin.ext e)) (fun e => huv (Fin.ext e)) c with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [Fin.ext e1, Fin.ext e2]; exact k
    · rw [Fin.ext e1, Fin.ext e2]; exact k.symm
  · exact h a b hd

/-- the box is unchanged under `P` -/
def Stab (t : List (Triple N)) (X : ℕ) (P : Equiv.Perm (Fin N)) : Prop := ∀ a b, (a, b) ∈ darts t → fld X (ix (P a) (P b)) = fld X (ix a b)

/-- **The same points in the numbering changed by a symmetry that leaves the box unchanged** -/
theorem Rz.sym {c0 : ℝ} {t : List (Triple N)} {X : ℕ} {Y : Fin N → V} {s P : Equiv.Perm (Fin N)} (h : Rz c0 t X Y s) (hP : IsAut t P) (st : Stab t X P) :
    Rz c0 t X Y (P.trans s) := by
  obtain ⟨T, R, g, r, M, S, hX⟩ := h
  have hX' : InX c0 t X (Y ∘ P.trans s) := by
    rw [inX_iff] at hX ⊢
    intro a b hd
    rw [← st a b hd]
    exact hX _ _ (hP.dart r S hd)
  rcases hP.shows r S with S' | S'
  · exact ⟨T, R, g, r, M, S', hX'⟩
  · exact ⟨T.flip, _, _, r.flip, M.flip r, S', hX'⟩

theorem Rz.put {c0 : ℝ} {t : List (Triple N)} {X r : ℕ} {Y : Fin N → V} {s : Equiv.Perm (Fin N)} (h : Rz c0 t X Y s) {u v : Fin N} (hd : (u, v) ∈ darts t)
    (hr : r < 16777216) (k : E c0 (Y ∘ s) r u v) : Rz c0 t (put X (ix u v) r) Y s := by
  obtain ⟨T, R, g, r', M, S, hX⟩ := h
  have ne : ∀ a b, (a, b) ∈ darts t → a ≠ b := fun a b h e => r'.ne (S.dart_iff.mp h) (by rw [e])
  exact ⟨T, R, g, r', M, S, inX_put ne hX (ne _ _ hd) hr k⟩

/-! ### Cuts -/
theorem low_lt {f cut : ℕ} (h : cut < 4096) : low f cut < 16777216 := by
  show f % 4096 + 4096 * cut < _; have := Nat.mod_lt f (y := 4096) (by norm_num); omega
theorem high_lt {f cut : ℕ} (hf : f < 16777216) (h : cut < 4096) : high f cut < 16777216 := by
  show cut + 4096 * (f / 4096) < _; omega
theorem inF_split {f cut : ℕ} {x : ℝ} (hc : cut < 4096) (h : InF f x) : InF (low f cut) x ∨ InF (high f cut) x := by
  have l1 : low f cut % 4096 = f % 4096 := by show (f % 4096 + 4096 * cut) % 4096 = _; omega
  have l2 : low f cut / 4096 = cut := by show (f % 4096 + 4096 * cut) / 4096 = _; omega
  have h1 : high f cut % 4096 = cut := by show (cut + 4096 * (f / 4096)) % 4096 = _; omega
  have h2 : high f cut / 4096 = f / 4096 := by show (cut + 4096 * (f / 4096)) / 4096 = _; omega
  unfold InF
  rw [l1, l2, h1, h2]
  rcases le_total (1024 * x) cut with c | c
  · exact Or.inl ⟨h.1, Or.inr c⟩
  · exact Or.inr ⟨c, h.2⟩

/-! ### The numbers of the certificate -/
section
variable [NeZero N] {F : ℕ}
/-- all labels are less than `N` -/
def Lab (N n F : ℕ) : Prop := ∀ f ∈ dec n F, f.1 < N ∧ f.2.1 < N ∧ f.2.2 < N
theorem fin_val {x : ℕ} (h : x < N) : ((fin N x : Fin N) : ℕ) = x := Nat.mod_eq_of_lt h
theorem dec_succ (n F : ℕ) : dec (n + 1) F = (F % 32, (F >>> 5) % 32, (F >>> 10) % 32) :: dec n (F >>> 15) := rfl
theorem bor {a c : Bool} : (Bool.rec (motive := fun _ => Bool) a true c : Bool) = true ↔ c = true ∨ a = true := by cases c <;> simp
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

omit [NeZero N] in
theorem labOK_sound {n : ℕ} : ∀ F, labOK N n F = true → Lab N n F := by
  induction n with
  | zero => intro F _ f hf; exact absurd hf (by simp [dec])
  | succ n ih =>
    intro F h
    have h : and2 (Nat.blt (F % 32) N) (and2 (Nat.blt ((F >>> 5) % 32) N) (and2 (Nat.blt ((F >>> 10) % 32) N) (labOK N n (F >>> 15)))) = true := h
    simp only [and2_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro f hf
    rw [dec_succ] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨by simpa using h1, by simpa using h2, by simpa using h3⟩
    · exact ih _ h4 f hf

theorem dartF_sound {u v n : ℕ} : ∀ F, dartF u v n F = true → ∃ f ∈ dec n F, (u = f.1 ∧ v = f.2.1) ∨ (u = f.2.1 ∧ v = f.2.2) ∨ (u = f.2.2 ∧ v = f.1) := by
  induction n with
  | zero => intro F h; exact absurd h (by simp [dartF])
  | succ n ih =>
    intro F h
    have h : (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (dartF u v n (F >>> 15)) true
      (and2 (Nat.beq u ((F >>> 10) % 32)) (Nat.beq v (F % 32)))) true (and2 (Nat.beq u ((F >>> 5) % 32)) (Nat.beq v ((F >>> 10) % 32)))) true
      (and2 (Nat.beq u (F % 32)) (Nat.beq v ((F >>> 5) % 32))) : Bool) = true := h
    simp only [bor, and2_iff, beq_iff] at h
    rw [dec_succ]
    rcases h with h | h | h | h
    · exact ⟨_, List.mem_cons_self .., Or.inl h⟩
    · exact ⟨_, List.mem_cons_self .., Or.inr (Or.inl h)⟩
    · exact ⟨_, List.mem_cons_self .., Or.inr (Or.inr h)⟩
    · obtain ⟨f, hf, h⟩ := ih _ h; exact ⟨f, List.mem_cons_of_mem _ hf, h⟩

theorem memF_sound {x y z n : ℕ} : ∀ F, memF x y z n F = true → (x, y, z) ∈ dec n F ∨ (y, z, x) ∈ dec n F ∨ (z, x, y) ∈ dec n F := by
  induction n with
  | zero => intro F h; exact absurd h (by simp [memF])
  | succ n ih =>
    intro F h
    have h : (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (memF x y z n (F >>> 15)) true
      (and2 (Nat.beq x ((F >>> 10) % 32)) (and2 (Nat.beq y (F % 32)) (Nat.beq z ((F >>> 5) % 32))))) true
      (and2 (Nat.beq x ((F >>> 5) % 32)) (and2 (Nat.beq y ((F >>> 10) % 32)) (Nat.beq z (F % 32))))) true
      (and2 (Nat.beq x (F % 32)) (and2 (Nat.beq y ((F >>> 5) % 32)) (Nat.beq z ((F >>> 10) % 32)))) : Bool) = true := h
    simp only [bor, and2_iff, beq_iff] at h
    simp only [dec_succ, List.mem_cons, Prod.mk.injEq]
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h
    · exact Or.inl (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h1, h2⟩))
    · exact Or.inr (Or.inl (Or.inl ⟨h2, h3, h1⟩))
    · rcases ih _ h with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr (Or.inr h))

theorem autF_sound {p s n F0 k : ℕ} : ∀ F, autF p s n F0 k F = true → ∀ f ∈ dec k F,
    (if s = 1 then memF (pm p f.2.1) (pm p f.1) (pm p f.2.2) n F0 else memF (pm p f.1) (pm p f.2.1) (pm p f.2.2) n F0) = true := by
  induction k with
  | zero => intro F _ f hf; exact absurd hf (by simp [dec])
  | succ k ih =>
    intro F h
    have h : and2 (Bool.rec (motive := fun _ => Bool) (memF (pm p (F % 32)) (pm p ((F >>> 5) % 32)) (pm p ((F >>> 10) % 32)) n F0)
      (memF (pm p ((F >>> 5) % 32)) (pm p (F % 32)) (pm p ((F >>> 10) % 32)) n F0) (Nat.beq s 1)) (autF p s n F0 k (F >>> 15)) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    intro f hf
    rw [dec_succ] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · by_cases c : s = 1
      · subst c; exact h1
      · rw [if_neg c]
        have : Nat.beq s 1 = false := Bool.eq_false_iff.mpr fun k => c (beq_iff.mp k)
        rw [this] at h1; exact h1
    · exact ih _ h2 f hf

theorem stab_sound {X p n : ℕ} : ∀ F, stab X p n F = true → ∀ f ∈ dec n F, fld X (ix (pm p f.1) (pm p f.2.1)) = fld X (ix f.1 f.2.1) ∧
    fld X (ix (pm p f.2.1) (pm p f.2.2)) = fld X (ix f.2.1 f.2.2) ∧ fld X (ix (pm p f.2.2) (pm p f.1)) = fld X (ix f.2.2 f.1) := by
  induction n with
  | zero => intro F _ f hf; exact absurd hf (by simp [dec])
  | succ n ih =>
    intro F h
    have h : and2 (Nat.beq (fld X (ix (pm p (F % 32)) (pm p ((F >>> 5) % 32)))) (fld X (ix (F % 32) ((F >>> 5) % 32))))
      (and2 (Nat.beq (fld X (ix (pm p ((F >>> 5) % 32)) (pm p ((F >>> 10) % 32)))) (fld X (ix ((F >>> 5) % 32) ((F >>> 10) % 32))))
      (and2 (Nat.beq (fld X (ix (pm p ((F >>> 10) % 32)) (pm p (F % 32)))) (fld X (ix ((F >>> 10) % 32) (F % 32)))) (stab X p n (F >>> 15)))) = true := h
    simp only [and2_iff, beq_iff] at h
    intro f hf
    rw [dec_succ] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · exact ih _ h.2.2.2 f hf

theorem mem_triples {x y z : ℕ} (h : (x, y, z) ∈ dec (2 * N - 4) F) : (fin N x, fin N y, fin N z) ∈ triples N F := List.mem_map.mpr ⟨_, h, rfl⟩
theorem mem_triples_iff {f : Triple N} : f ∈ triples N F ↔ ∃ g ∈ dec (2 * N - 4) F, (fin N g.1, fin N g.2.1, fin N g.2.2) = f := List.mem_map

/-- the permutation of a checked symmetry -/
theorem autOK_sound (lab : Lab N (2 * N - 4) F) {p q s : ℕ} (h : autOK N (2 * N - 4) F p q s = true) :
    ∃ P : Equiv.Perm (Fin N), (∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i) ∧ IsAut (triples N F) P := by
  obtain ⟨h1, h2⟩ := and2_iff.mp h
  have h1 : ∀ i < N, pm q i < N ∧ pm p i < N ∧ pm p (pm q i) = i := fun i hi => by
    have := all_iff.mp h1 i hi
    simp only [and2_iff, beq_iff] at this
    exact ⟨by simpa using this.1, by simpa using this.2.1, this.2.2⟩
  let f : Fin N → Fin N := fun i => ⟨pm p i, (h1 i i.2).2.1⟩
  have sur : Function.Surjective f := fun i => ⟨⟨pm q i, (h1 i i.2).1⟩, Fin.ext (h1 i i.2).2.2⟩
  let P : Equiv.Perm (Fin N) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr sur, sur⟩
  have hP : ∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i := fun i => rfl
  have hfin : ∀ x < N, P (fin N x) = fin N (pm p x) := fun x hx => Fin.ext (by rw [hP, fin_val hx, fin_val (h1 x hx).2.1])
  refine ⟨P, hP, ?_⟩
  have key := autF_sound F h2
  have mem : ∀ {x y z}, memF x y z (2 * N - 4) F = true → HasT (triples N F) (fin N x) (fin N y) (fin N z) := fun h => by
    rcases memF_sound F h with h | h | h
    · exact Or.inl (mem_triples h)
    · exact Or.inr (Or.inl (mem_triples h))
    · exact Or.inr (Or.inr (mem_triples h))
  by_cases c : s = 1
  · right
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_triples_iff.mp hf
    have := key g hg
    rw [if_pos c] at this
    obtain ⟨l1, l2, l3⟩ := lab g hg
    simp only [hfin _ l1, hfin _ l2, hfin _ l3]
    exact mem this
  · left
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_triples_iff.mp hf
    have := key g hg
    rw [if_neg c] at this
    obtain ⟨l1, l2, l3⟩ := lab g hg
    simp only [hfin _ l1, hfin _ l2, hfin _ l3]
    exact mem this

theorem stab_perm (lab : Lab N (2 * N - 4) F) {X p : ℕ} (h : stab X p (2 * N - 4) F = true) {P : Equiv.Perm (Fin N)} (hP : ∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i) :
    Stab (triples N F) X P := by
  intro a b hd
  obtain ⟨f, hf, hd⟩ := mem_darts.mp hd
  obtain ⟨g, hg, rfl⟩ := mem_triples_iff.mp hf
  obtain ⟨l1, l2, l3⟩ := lab g hg
  obtain ⟨k1, k2, k3⟩ := stab_sound F h g hg
  rw [hP, hP]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [fin_val l1, fin_val l2, fin_val l3] <;> assumption
end

/-! ### The steps -/
section
variable [NeZero N] {F : ℕ} {T : Tb} {D : Db}

omit [NeZero N] in
/-- the labels are tested by every certificate -/
theorem facesB_lab (C E Z : ℕ) (f : ℕ → ℕ → Bool) : ∀ k F B m a : ℕ, facesB T D N C E Z f k F B m a = true → Lab N k F := by
  intro k
  induction k with
  | zero => intro F B m a _ g hg; exact absurd hg (by simp [dec])
  | succ k ih =>
    intro F B m1 a hf
    have e : facesB T D N C E Z f (k + 1) F B m1 a = and2 (and2 (Nat.blt (F % 32) N) (and2 (Nat.blt ((F >>> 5) % 32) N) (Nat.blt ((F >>> 10) % 32) N)))
      (edge E (F % 32) ((F >>> 5) % 32) fun e0 o0 => sd T.a (wt C (F % 32) + wt C ((F >>> 5) % 32)) e0 o0 fun S0 A0 =>
       edge E ((F >>> 5) % 32) ((F >>> 10) % 32) fun e1 o1 => sd T.b (wt C ((F >>> 5) % 32) + wt C ((F >>> 10) % 32)) e1 o1 fun S1 A1 =>
       edge E ((F >>> 10) % 32) (F % 32) fun e2 o2 => sd T.c (wt C ((F >>> 10) % 32) + wt C (F % 32)) e2 o2 fun S2 A2 =>
       and2 (Nat.ble (A0 + (A1 + A2)) 4095) (and2 (Nat.ble (B % 4294967296) 2147483647) (and2 (leB T.one (S0 + (S1 + S2)) (B % 4294967296)
          (sMask T.one D.a (fld Z (ix (F % 32) ((F >>> 5) % 32))) (sMask T.one D.b (fld Z (ix ((F >>> 5) % 32) ((F >>> 10) % 32)))
            (sMask T.one D.c (fld Z (ix ((F >>> 10) % 32) (F % 32))) 0))))
         (facesB T D N C E Z f k (F >>> 15) (B >>> 32) (m1 + B % 4294967296) (a + (A0 + (A1 + A2))))))) := rfl
    rw [e] at hf
    clear e
    simp only [edge_eq, sd_eq, and2_iff] at hf
    obtain ⟨⟨hx, hy, hz⟩, hA, hM, hl, hr⟩ := hf
    intro g hg
    rw [dec_succ] at hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨by simpa using hx, by simpa using hy, by simpa using hz⟩
    · exact ih _ _ _ _ hr g hg
omit [NeZero N] in
theorem oneB_lab {C Z : ℕ} (h : oneB T D N F C Z = true) : Lab N (2 * N - 4) F := facesB_lab _ _ _ _ _ _ _ _ _ h

/-- the checked symmetries -/
def Syms (F : ℕ) (N : ℕ) [NeZero N] (A : List ℕ) : Prop := ∀ p ∈ A, ∃ P : Equiv.Perm (Fin N), (∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i) ∧ IsAut (triples N F) P

theorem autsOK_sound (lab : Lab N (2 * N - 4) F) {A : List (ℕ × ℕ × ℕ)} (h : autsOK N (2 * N - 4) F A = true) : Syms F N (A.map Prod.fst) := by
  induction A with
  | nil => intro p hp; exact absurd hp (by simp)
  | cons a A ih =>
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact autOK_sound lab h1
    · exact ih h2 p hp

theorem putO_cons (X n F u v r p : ℕ) (A : List ℕ) :
    putO X n F u v r (p :: A) = if stab X p n F = true then put (putO X n F u v r A) (ix (pm p u) (pm p v)) r else putO X n F u v r A := by
  show (Bool.rec (motive := fun _ => ℕ) (putO X n F u v r A) (put (putO X n F u v r A) (ix (pm p u) (pm p v)) r) (stab X p n F) : ℕ) = _
  cases stab X p n F <;> rfl

/-- one bound for an edge and its images -/
theorem Rz.putO {c0 : ℝ} {X r : ℕ} {Y : Fin N → V} {s : Equiv.Perm (Fin N)} (h : Rz c0 (triples N F) X Y s) {u v : Fin N} (hd : (u, v) ∈ darts (triples N F))
    (hr : r < 16777216) (k : E c0 (Y ∘ s) r u v) {A : List ℕ} (hA : Syms F N A)
    (kA : ∀ p ∈ A, stab X p (2 * N - 4) F = true → ∀ P : Equiv.Perm (Fin N), (∀ i : Fin N, ((P i : Fin N) : ℕ) = pm p i) → IsAut (triples N F) P → E c0 (Y ∘ s) r (P u) (P v)) :
    Rz c0 (triples N F) (putO X (2 * N - 4) F u v r A) Y s := by
  induction A with
  | nil => exact h.put hd hr k
  | cons p A ih =>
    have ih := ih (fun q hq => hA q (List.mem_cons_of_mem _ hq)) (fun q hq => kA q (List.mem_cons_of_mem _ hq))
    rw [putO_cons]
    split_ifs with c
    · obtain ⟨P, hP, hAut⟩ := hA p (List.mem_cons_self ..)
      have e := kA p (List.mem_cons_self ..) c P hP hAut
      obtain ⟨T, R, g, r', M, S, hX⟩ := id h
      rw [← hP, ← hP]
      exact ih.put (hAut.dart r' S hd) hr e
    · exact ih

/-- as a rewriting rule with proof terms: the kernel must not compare the two sides of `run_cons` by reduction -/
theorem force_id {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := by
  have h : force e f = f e := force_eq e f
  exact Eq.trans h (Eq.refl _)

omit [NeZero N] in
theorem run_cons (st : Stp) (A : List ℕ) (l : List Stp) (n X X' : ℕ) : run T D N n F A (st :: l) X X' =
    and2 (and2 (Nat.blt st.cut 4096) (and2 (Nat.blt st.u N) (and2 (Nat.blt st.v N) (dartF st.u st.v n F))))
     (Bool.rec (motive := fun _ => Bool)
      (and2 (oneB T D N F st.C (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))))
        (run T D N n F A l (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A) X'))
      (and2 (oneB T D N F st.C (putO X n F st.u st.v (Bool.rec (motive := fun _ => Nat) (low (fld X (ix st.u st.v)) st.cut) (high (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1)) A))
        (run T D N n F A l (put X (ix st.u st.v) (Bool.rec (motive := fun _ => Nat) (high (fld X (ix st.u st.v)) st.cut) (low (fld X (ix st.u st.v)) st.cut) (Nat.beq st.s 1))) X'))
      (Nat.beq st.g 1)) := by
  unfold run; simp -implicitDefEqProofs only [force_id]

/-- **One step**: `r` the part that is retained, `e` the part that the certificate excludes -/
theorem step_sound {c0 : ℝ} {Y : Fin N → V} {X r e C g : ℕ} {u v : Fin N} {A : List ℕ} (hd : (u, v) ∈ darts (triples N F)) (lab : Lab N (2 * N - 4) F) (hA : Syms F N A)
    (hr : r < 16777216) (he : e < 16777216) (split : ∀ x, InF (fld X (ix u v)) x → InF e x ∨ InF r x)
    (one : ∀ C Z, oneB T D N F C Z = true → ∀ s, ¬ Rz c0 (triples N F) Z Y s) {R : ℕ → Bool}
    (h : (Bool.rec (motive := fun _ => Bool) (and2 (oneB T D N F C (put X (ix u v) e)) (R (putO X (2 * N - 4) F u v r A)))
      (and2 (oneB T D N F C (putO X (2 * N - 4) F u v e A)) (R (put X (ix u v) r))) (Nat.beq g 1) : Bool) = true)
    {s : Equiv.Perm (Fin N)} (hs : Rz c0 (triples N F) X Y s) : ∃ X1, R X1 = true ∧ ∃ s', Rz c0 (triples N F) X1 Y s' := by
  have dich : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') e u v ∨ E c0 (Y ∘ s') r u v := by
    rintro s' ⟨T, R, g, r', M, S, hX⟩
    exact split _ (inX_iff.mp hX u v hd)
  cases hg : Nat.beq g 1 with
  | false =>
    rw [hg] at h
    have h : and2 (oneB T D N F C (put X (ix u v) e)) (R (putO X (2 * N - 4) F u v r A)) = true := h
    rw [and2_iff] at h
    obtain ⟨h1, h2⟩ := h
    have no := one _ _ h1
    have key : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') r u v := fun {s'} hs' => (dich hs').resolve_left fun k => no s' (Rz.put hs' hd he k)
    exact ⟨_, h2, s, hs.putO hd hr (key hs) hA fun p _ hst P hP hAut => (key (hs.sym hAut (stab_perm lab hst hP))).perm⟩
  | true =>
    rw [hg] at h
    have h : and2 (oneB T D N F C (putO X (2 * N - 4) F u v e A)) (R (put X (ix u v) r)) = true := h
    rw [and2_iff] at h
    obtain ⟨h1, h2⟩ := h
    have no' := one _ _ h1
    by_contra no
    have key : ∀ {s'}, Rz c0 (triples N F) X Y s' → E c0 (Y ∘ s') e u v := fun {s'} hs' => (dich hs').resolve_right fun k => no ⟨_, h2, s', Rz.put hs' hd hr k⟩
    exact no' s (hs.putO hd he (key hs) hA fun p _ hst P hP hAut => (key (hs.sym hAut (stab_perm lab hst hP))).perm)

theorem run_sound_aux {c0 : ℝ} {Y : Fin N → V} (one : ∀ C Z, oneB T D N F C Z = true → ∀ s, ¬ Rz c0 (triples N F) Z Y s)
    {Aut : List (ℕ × ℕ × ℕ)} (auts : autsOK N (2 * N - 4) F Aut = true) {X' : ℕ} (l : List Stp) :
    ∀ X, run T D N (2 * N - 4) F (Aut.map Prod.fst) l X X' = true → ∀ s, Rz c0 (triples N F) X Y s → ∃ s', Rz c0 (triples N F) X' Y s' := by
  induction l with
  | nil => intro X h s hs; have h : Nat.beq X X' = true := h; rw [beq_iff] at h; exact ⟨s, h ▸ hs⟩
  | cons st l ih =>
    intro X h s hs
    rw [run_cons] at h
    obtain ⟨h0, h⟩ := and2_iff.mp h
    simp only [and2_iff] at h0
    obtain ⟨hc, hu, hv, hd⟩ := h0
    have hc : st.cut < 4096 := by simpa using hc
    have hu : st.u < N := by simpa using hu
    have hv : st.v < N := by simpa using hv
    have lab : Lab N (2 * N - 4) F := by
      cases hg : Nat.beq st.g 1 <;> rw [hg] at h <;> exact oneB_lab (and2_iff.mp h).1
    have hd : ((⟨st.u, hu⟩ : Fin N), (⟨st.v, hv⟩ : Fin N)) ∈ darts (triples N F) := by
      obtain ⟨f, hf, hd⟩ := dartF_sound F hd
      obtain ⟨l1, l2, l3⟩ := lab f hf
      refine mem_darts.mpr ⟨_, mem_triples (x := f.1) (y := f.2.1) (z := f.2.2) hf, ?_⟩
      simp only [Fin.ext_iff, fin_val l1, fin_val l2, fin_val l3]
      exact hd
    have hf := fld_lt X (ix st.u st.v)
    obtain ⟨X1, h1, s1, hs1⟩ : ∃ X1, run T D N (2 * N - 4) F (Aut.map Prod.fst) l X1 X' = true ∧ ∃ s', Rz c0 (triples N F) X1 Y s' := by
      cases hs' : Nat.beq st.s 1 with
      | false =>
        rw [hs'] at h
        exact step_sound (R := fun Z => run T D N (2 * N - 4) F (Aut.map Prod.fst) l Z X') hd lab (autsOK_sound lab auts) (high_lt hf hc) (low_lt hc)
          (fun x hx => inF_split hc hx) one h hs
      | true =>
        rw [hs'] at h
        exact step_sound (R := fun Z => run T D N (2 * N - 4) F (Aut.map Prod.fst) l Z X') hd lab (autsOK_sound lab auts) (low_lt hc) (high_lt hf hc)
          (fun x hx => (inF_split hc hx).symm) one h hs
    exact ih X1 h1 s1 hs1

/-- **An accepted list of steps leads from the box `X` to the box `X'`.** -/
theorem run_sound {c0 : ℝ} (one : ∀ C Z, oneB T D N F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples N F) Z Y s)
    {Aut : List (ℕ × ℕ × ℕ)} (auts : autsOK N (2 * N - 4) F Aut = true) {l : List Stp} {X X' : ℕ}
    (h : run T D N (2 * N - 4) F (Aut.map Prod.fst) l X X' = true) :
    ∀ Y s, Sep c0 Y → Rz c0 (triples N F) X Y s → ∃ s', Rz c0 (triples N F) X' Y s' :=
  fun Y s hY hs => run_sound_aux (fun C Z hC s' => one C Z hC Y s' hY) auts l X h s hs
end

end Tammes.CertK

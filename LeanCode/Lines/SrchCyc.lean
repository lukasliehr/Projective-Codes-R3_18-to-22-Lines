import Lines.SrchCycK
import Lines.SrchFam

/-! # Exit J: a closed route and a path that crosses it once cannot lie on a sphere

`pot`: for a permutation `σ` that moves every point of a closed route to the next one there is a function on the darts of the triangulation that is constant on the faces, jumps by one at the edges of the
route and is the same on both sides of every other edge (`Sphere.fill`, the form of the Jordan curve theorem of the library). `side_ok`: the order of the neighbours at a vertex of the route says on
which side an edge leaves. `okJ_false`: the data of an exit J cannot belong to a triangulation of the sphere. -/

set_option linter.unusedSectionVars false
noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen.Cy
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N}

theorem hits (x y : Fin N) : hit x y = if x = y then 1 else 0 := rfl
theorem pot (S : T.Sphere) (σ : Equiv.Perm (Fin N)) (he : ∀ x, σ x ≠ x → T.edge x (σ x)) : ∃ p : Fin N → Fin N → ℝ,
    ∀ a b, T.edge a b → p a b = p b (T.turn a b) ∧ p a b - p b a = (if σ a = b then 1 else 0) - (if σ b = a then 1 else 0) := by
  set F := univ.filter fun x => σ x ≠ x with hF
  have mv : ∀ f : Fin N → ℝ, (∀ x, σ x = x → f x = 0) → ((F.toList.map fun x => (x, σ x)).map fun e => f e.1).sum = ∑ x, f x := fun f h => by
    rw [List.map_map, show ((fun e : Fin N × Fin N => f e.1) ∘ fun x => (x, σ x)) = f from rfl, Finset.sum_map_toList]
    exact sum_subset (subset_univ _) fun x _ hx => h x (by simpa [hF] using hx)
  have mem : ∀ e ∈ F.toList.map (fun x => (x, σ x)), e.2 = σ e.1 := fun e h => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp h; rfl
  obtain ⟨p, hp⟩ := S.fill (F.toList.map fun x => (x, σ x)) (fun e h => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact he x (by simpa [hF] using hx)) fun i => by
    have := mv (fun x => hit x i - hit (σ x) i) fun x h => by rw [h, sub_self]
    rw [flux, List.map_congr_left (g := fun e => hit e.1 i - hit (σ e.1) i) fun e h => by rw [mem e h], this, sum_sub_distrib, Equiv.sum_comp σ fun x => hit x i, sub_self]
  refine ⟨p, fun a b e => ⟨(hp a b e).1, ?_⟩⟩
  rw [(hp a b e).2, wind]
  have := mv (fun x => mark x (σ x) a b) fun x h => by rw [h, mark]; ring
  rw [List.map_congr_left (g := fun e => mark e.1 (σ e.1) a b) fun e h => by rw [mem e h], this]
  have one : ∀ a b, ∑ x, hit x a * hit (σ x) b = if σ a = b then 1 else 0 := fun a b => by
    rw [sum_eq_single a (fun x _ hx => by rw [hits, if_neg hx, zero_mul]) fun h => absurd (mem_univ _) h, hits, if_pos rfl, one_mul, hits]
  simp only [mark, sum_sub_distrib, one]

/-! ## Around one vertex -/

/-- the labels around the vertex `w`: `f x` follows `x` -/
structure Rd (T : Atlas N) (f : ℕ → ℕ) (φ : ℕ → Fin N) (L : ℕ → Prop) (w : Fin N) : Prop where
  zero : f 0 = 0
  dom : ∀ x, f x ≠ 0 → L x ∧ L (f x) ∧ T.edge (φ x) w ∧ T.turn (φ x) w = φ (f x)
  inj : ∀ x y, L x → L y → φ x = φ y → x = y

variable {f : ℕ → ℕ} {φ : ℕ → Fin N} {L : ℕ → Prop} {w : Fin N} {R a e n c s u t x : ℕ} {p : Fin N → Fin N → ℝ} {v : ℝ}
theorem ne_iff {x y : ℕ} {b : Bool} : ne x y b = true ↔ x ≠ y ∧ b = true := by
  unfold ne; rw [sel_eq]; split_ifs with h
  · simp [beq_iff.mp h]
  · simp [show x ≠ y from fun e => h (beq_iff.mpr e)]
theorem walk_zero : ∀ {x : ℕ}, walk R a e 0 x = true ↔ x = e := beq_iff
theorem force_eq {α : Type} (e : ℕ) (f : ℕ → α) : Tammes.FaceK.force e f = f e := by cases e <;> rfl
theorem walk_succ {x : ℕ} : walk R a e (n + 1) x = true ↔ (R >>> (8 * x)) &&& 255 ≠ a ∧ walk R a e n ((R >>> (8 * x)) &&& 255) = true := by
  show Tammes.FaceK.force ((R >>> (8 * x)) &&& 255) (fun y => ne y a (walk R a e n y)) = true ↔ _
  rw [force_eq, ne_iff]
theorem walk_nil (hf : ∀ x, L x ∨ x = 0 → (R >>> (8 * x)) &&& 255 = f x) (z : f 0 = 0) : ∀ n, walk R a e n 0 = true → e = 0
  | 0, h => (walk_zero.mp h).symm
  | n + 1, h => by have := (walk_succ.mp h).2; rw [hf 0 (Or.inr rfl), z] at this; exact walk_nil hf z n this

section
variable (reg : T.Regular) (hf : ∀ x, L x ∨ x = 0 → (R >>> (8 * x)) &&& 255 = f x) (rd : Rd T f φ L w) (tr : ∀ a b, T.edge a b → p a b = p b (T.turn a b))
  (hs : p (φ s) w = v) (ht : p w (φ t) = v) (hx : ∀ z, T.edge z w → z ≠ φ s → z ≠ φ t → p z w = p w z) (Ls : L s) (Lt : L t) (Lu : L u) (us : u ≠ s) (ut : u ≠ t) (L0 : ¬ L 0)
include reg hf rd tr hs ht hx Ls Lt Lu us ut L0
omit tr hs ht hx Ls Lt Lu us ut L0 hf in
theorem nex (E : T.edge (φ x) w) (e : T.turn (φ x) w = φ (f x)) : T.edge (φ (f x)) w := by rw [← e]; exact reg.rev (reg.post E)
/-- from `s` to `u` -/
theorem walk1 : ∀ n x, L x → p (φ x) w = v → walk R t u n x = true → x = u ∨ p w (φ u) = v
  | 0, x, _, _, h => Or.inl (walk_zero.mp h)
  | n + 1, x, l, q, h => by
    obtain ⟨h1, h2⟩ := walk_succ.mp h
    rw [hf x (Or.inl l)] at h1 h2
    have nz : f x ≠ 0 := fun z => L0 (by rw [z] at h2; rwa [walk_nil hf rd.zero n h2] at Lu)
    obtain ⟨-, d2, d3, d4⟩ := rd.dom x nz
    have r : p w (φ (f x)) = v := by rw [← d4, ← tr _ _ d3, q]
    by_cases e : f x = u
    · right; rw [← e, r]
    have q' : p (φ (f x)) w = v := by
      by_cases k : f x = s
      · rw [k, hs]
      rw [← r]
      exact hx _ (nex reg rd d3 d4) (fun h => k (rd.inj _ _ d2 Ls h)) fun h => h1 (rd.inj _ _ d2 Lt h)
    exact Or.inr ((walk1 n _ d2 q' h2).resolve_left e)
/-- from `u` to `t` -/
theorem walk2 : ∀ n x, L x → x ≠ t → walk R s t n x = true → p (φ x) w = v
  | 0, x, _, xt, h => absurd (walk_zero.mp h) xt
  | n + 1, x, l, xt, h => by
    obtain ⟨h1, h2⟩ := walk_succ.mp h
    rw [hf x (Or.inl l)] at h1 h2
    have nz : f x ≠ 0 := fun z => L0 (by rw [z] at h2; rwa [walk_nil hf rd.zero n h2] at Lt)
    obtain ⟨-, d2, d3, d4⟩ := rd.dom x nz
    rw [tr _ _ d3, d4]
    by_cases e : f x = t
    · rw [e, ht]
    rw [← hx _ (nex reg rd d3 d4) (fun h => h1 (rd.inj _ _ d2 Ls h)) fun h => e (rd.inj _ _ d2 Lt h)]
    exact walk2 n _ d2 e h2
omit reg tr hs ht hx us ut Lt in
/-- from `t` to `s` -/
theorem walk3 : ∀ n x, L x → x ≠ u → walk R u s n x = true → ∃ S : Finset (Fin N), (φ x ∈ S ∨ x = s) ∧ φ u ∉ S ∧ ∀ z ∈ S, T.turn z w ∈ S ∨ T.turn z w = φ s
  | 0, x, _, _, h => ⟨∅, Or.inr (walk_zero.mp h), by simp, by simp⟩
  | n + 1, x, l, xu, h => by
    obtain ⟨h1, h2⟩ := walk_succ.mp h
    rw [hf x (Or.inl l)] at h1 h2
    have nz : f x ≠ 0 := fun z => L0 (by rw [z] at h2; rwa [walk_nil hf rd.zero n h2] at Ls)
    obtain ⟨-, d2, -, d4⟩ := rd.dom x nz
    obtain ⟨S, s1, s2, s3⟩ := walk3 n _ d2 h1 h2
    refine ⟨insert (φ x) S, Or.inl (mem_insert_self _ _), fun m => ?_, fun z m => ?_⟩
    · rcases mem_insert.mp m with m | m
      · exact xu (rd.inj _ _ Lu l m).symm
      · exact s2 m
    · rcases mem_insert.mp m with rfl | m
      · rw [d4]
        rcases s1 with k | k
        · exact Or.inl (mem_insert_of_mem k)
        · exact Or.inr (by rw [k])
      · exact (s3 z m).imp_left mem_insert_of_mem

/-- **The side of an edge.** The value of `p` is `v` in front of `s → w → t`; the neighbour `u` comes after `s` and before `t`. -/
theorem side_ok (Es : T.edge (φ s) w) (Eu : T.edge (φ u) w)
    (h : walk R t u n s = true ∨ walk R s t n u = true ∨ walk R u s n t = true) : p w (φ u) = v ∧ p (φ u) w = v := by
  have eq : p (φ u) w = p w (φ u) := hx _ Eu (fun h => us (rd.inj _ _ Lu Ls h)) fun h => ut (rd.inj _ _ Lu Lt h)
  have : p w (φ u) = v ∨ p (φ u) w = v := by
    rcases h with h | h | h
    · exact Or.inl ((walk1 reg hf rd tr hs ht hx Ls Lt Lu us ut L0 n s Ls hs h).resolve_left us.symm)
    · exact Or.inr (walk2 reg hf rd tr hs ht hx Ls Lt Lu us ut L0 n u Lu ut h)
    · obtain ⟨S, s1, s2, s3⟩ := walk3 hf rd Ls Lu L0 n t Lt ut.symm h
      have key := reg.cycle w (fun z => z ∈ S ∨ p z w = v) (fun z E hz => by
        rcases hz with hz | hz
        · exact (s3 z hz).imp_right fun e => by rw [e, hs]
        · have r : p w (T.turn z w) = v := by rw [← tr _ _ E, hz]
          by_cases k1 : T.turn z w = φ s
          · right; rw [k1, hs]
          by_cases k2 : T.turn z w = φ t
          · rcases s1 with k | k
            · left; rwa [k2]
            · right; rw [k2, k, hs]
          right
          rw [hx _ (reg.rev (reg.post E)) k1 k2, r]) _ Es (Or.inr hs) _ Eu
      exact Or.inr (key.resolve_left s2)
  rcases this with h | h
  · exact ⟨h, eq.trans h⟩
  · exact ⟨eq.symm.trans h, h⟩
end

/-! ## Paths -/

theorem fi_lt {V q : ℕ} : fi V q < 64 := Nat.mod_lt _ (by norm_num)
theorem fi_shift {V i q : ℕ} : fi (V >>> (6 * i)) q = fi V (i + q) := by
  show V >>> (6 * i) >>> (6 * q) % 64 = V >>> (6 * (i + q)) % 64
  rw [← Nat.shiftRight_add, Nat.mul_add]
/-- `x`, then the labels `W` -/
def sq (x W : ℕ) : ℕ → ℕ := fun q => Nat.casesOn q x fun q => fi W q
variable {K H D nn Z G : ℕ}
theorem sq_succ {x W q : ℕ} : sq (fi W 0) (W >>> 6) q = sq x W (q + 1) := by
  cases q with
  | zero => rfl
  | succ q => show fi (W >>> (6 * 1)) q = fi W (q + 1); rw [fi_shift, add_comm]
theorem path_ok {cont : ℕ → ℕ → ℕ → Bool} : ∀ (r : ℕ) {x U W : ℕ}, path K cont r x U W = true →
    (∀ q < r, kn K (sq x W q) (sq x W (q + 1)) = true) ∧ (∀ q < r, U.testBit (sq x W (q + 1)) = false) ∧ (∀ q q', q < q' → q' < r → sq x W (q + 1) ≠ sq x W (q' + 1)) ∧
      ∃ U', (∀ z, U'.testBit z = true ↔ U.testBit z = true ∨ ∃ q < r, sq x W (q + 1) = z) ∧ cont (sq x W r) U' (W >>> (6 * r)) = true
  | 0, x, U, W, h => ⟨by simp, by simp, by simp, U, by simp, h⟩
  | r + 1, x, U, W, h => by
    have h : Tammes.FaceK.force (Nat.mod W 64) (fun y => Tammes.FaceK.force (Nat.shiftLeft 1 y) fun p =>
      Tammes.FaceK.and2 (Nat.beq (Nat.land U p) 0) (Tammes.FaceK.and2 (kn K x y) (path K cont r y (Nat.lor U p) (Nat.shiftRight W 6)))) = true := h
    simp only [force_eq, and2_iff', beq_iff] at h
    obtain ⟨h1, h2, h3⟩ := h
    have y0 : Nat.mod W 64 = fi W 0 := rfl
    rw [y0] at h1 h2 h3
    have bt : ∀ z, (1 <<< fi W 0).testBit z = decide (z = fi W 0) := fun z => bit_one
    have h1 : U.testBit (fi W 0) = false := by
      have := congrArg (fun v => v.testBit (fi W 0)) (show U &&& (1 <<< fi W 0) = 0 from h1)
      simpa [Nat.testBit_and, bt] using this
    obtain ⟨k1, k2, k3, U', k4, k5⟩ := path_ok r h3
    have lo : ∀ z, (Nat.lor U (Nat.shiftLeft 1 (fi W 0))).testBit z = (U.testBit z || decide (z = fi W 0)) := fun z => by
      show (U ||| (1 <<< fi W 0)).testBit z = _
      rw [Nat.testBit_or, bt]
    have e : ∀ q, sq (fi W 0) (W >>> 6) q = sq x W (q + 1) := fun q => sq_succ
    refine ⟨fun q hq => ?_, fun q hq => ?_, fun q q' h hq => ?_, U', fun z => ?_, ?_⟩
    · cases q with
      | zero => exact h2
      | succ q => rw [← e, ← e]; exact k1 q (by omega)
    · cases q with
      | zero => exact h1
      | succ q =>
        rw [← e]
        have := k2 q (by omega)
        erw [lo] at this
        exact (Bool.or_eq_false_iff.mp this).1
    · cases q' with
      | zero => omega
      | succ q' =>
        rw [← e (q' + 1)]
        cases q with
        | zero =>
          have := k2 q' (by omega)
          erw [lo] at this
          exact fun h => (of_decide_eq_false (Bool.or_eq_false_iff.mp this).2) h.symm
        | succ q => rw [← e (q + 1)]; exact k3 q q' (by omega) (by omega)
    · rw [k4, lo, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ((h | h) | ⟨q, hq, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨0, by omega, h.symm⟩
        · exact Or.inr ⟨q + 1, by omega, by rw [← e]; exact h⟩
      · rintro (h | ⟨q, hq, h⟩)
        · exact Or.inl (Or.inl h)
        · cases q with
          | zero => exact Or.inl (Or.inr h.symm)
          | succ q => exact Or.inr ⟨q, by omega, by rw [← e] at h; exact h⟩
    · have k5 : cont (sq (fi W 0) (W >>> 6) r) U' (W >>> 6 >>> (6 * r)) = true := k5
      rw [e] at k5
      rwa [show W >>> (6 * (r + 1)) = W >>> 6 >>> (6 * r) by rw [← Nat.shiftRight_add]; congr 1; ring]

/-! ## The potential along the route and along the path -/

section
variable {σ : Equiv.Perm (Fin N)} {p : Fin N → Fin N → ℝ} {i o : Fin N} (reg : T.Regular)
  (hp : ∀ a b, T.edge a b → p a b = p b (T.turn a b) ∧ p a b - p b a = (if σ a = b then 1 else 0) - (if σ b = a then 1 else 0))
include hp
theorem flat {z : Fin N} (E : T.edge z w) (h1 : σ z ≠ w) (h2 : σ w ≠ z) : p z w = p w z := by
  have := (hp z w E).2; rw [if_neg h1, if_neg h2] at this; linarith
theorem jump (E : T.edge i w) (h1 : σ i = w) (h2 : σ w ≠ i) : p w i = p i w - 1 := by
  have := (hp i w E).2; rw [if_pos h1, if_neg h2] at this; linarith
include reg
theorem along (hi : σ i = w) (ho : σ w = o) (io : i ≠ o) (Ei : T.edge i w) (Eo : T.edge w o) : p w o = p i w := by
  by_contra h
  refine (reg.cycle w (fun z => p z w = p i w ∧ z ≠ o) (fun z E hz => ?_) i Ei ⟨rfl, io⟩ o (reg.rev Eo)).2 rfl
  have r : p w (T.turn z w) = p i w := by rw [← (hp _ _ E).1, hz.1]
  have k : T.turn z w ≠ o := fun e => h (by rw [← e, r])
  refine ⟨?_, k⟩
  by_cases q : T.turn z w = i
  · rw [q]
  · rw [flat hp (reg.rev (reg.post E)) (fun e => q (σ.injective (e.trans hi.symm))) fun e => k (e.symm.trans ho), r]
theorem inner (hw : σ w = w) (Ei : T.edge i w) (Eo : T.edge w o) : p w o = p i w := by
  have fl : ∀ z, T.edge z w → p z w = p w z := fun z E => flat hp E (fun e => reg.ne E (σ.injective (e.trans hw.symm))) fun e => reg.ne E (e.symm.trans hw)
  rw [← fl o (reg.rev Eo)]
  exact reg.cycle w (fun z => p z w = p i w) (fun z E hz => by rw [fl _ (reg.rev (reg.post E)), ← (hp _ _ E).1, hz]) i Ei rfl o (reg.rev Eo)
end

/-! ## The labels of a state -/

variable {τ : Equiv.Perm (Fin N)} {cost : Fin N → ℕ} {s' : ℕ}
theorem M2_eq : M2 = 1 <<< 0 ||| 1 <<< 4096 := by decide +kernel
theorem kn_ok (reg : T.Regular) (R : Real T τ D cost nn K H Z G s' φ) {x y : ℕ} (hx : x < 64) (hy : y < 64) (h : kn K x y = true) : Lb G x ∧ Lb G y ∧ T.edge (φ x) (φ y) := by
  have h : 1 ≤ (K >>> (64 * x + y)) &&& M2 := Nat.le_of_ble_eq_true h
  have : K.testBit (64 * x + y) = true ∨ K.testBit (4096 + (64 * x + y)) = true := by
    by_contra q
    simp only [not_or, Bool.not_eq_true] at q
    have : (K >>> (64 * x + y)) &&& M2 = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_and, Nat.testBit_shiftRight, M2_eq, Nat.testBit_or, bit_one, bit_one, Nat.zero_testBit]
      by_cases a : i = 0
      · rw [a, Nat.add_zero, q.1, Bool.false_and]
      by_cases b : i = 4096
      · rw [b, Nat.add_comm, q.2, Bool.false_and]
      · rw [decide_eq_false a, decide_eq_false b, Bool.or_false, Bool.and_false]
    omega
  rcases this with h | h
  · have t := (R.kv x hx y hy).1.mp h
    have d := R.part.dom _ _ t
    exact ⟨d.1, d.2.1, (R.part.edge _ _ t).1⟩
  · have t := (R.kv y hy x hx).2.mp h
    have d := R.part.dom _ _ t
    exact ⟨d.2.1, d.1, reg.rev (R.part.edge _ _ t).1⟩
theorem rd_ok (R : Real T τ D cost nn K H Z G s' φ) (w : ℕ) : Rd T (fun x => tf H x w) φ (Lb G) (φ w) where
  zero := by
    by_contra h
    have := (R.part.lt _ (R.part.dom _ _ h).1).1
    omega
  dom x h := ⟨(R.part.dom _ _ h).1, (R.part.dom _ _ h).2.2, R.part.edge _ _ h⟩
  inj := R.part.inj
theorem row_ok {w x : ℕ} (hw : w < 64) (hx : x < 64) : (((H >>> (512 * w)) % 2 ^ 512) >>> (8 * x)) &&& 255 = tf H x w := by
  rw [tf_eq hx hw, th]
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 8
  · rw [fld_bit hi, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show 255 = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      decide_eq_true (show 8 * x + i < 512 by omega), Bool.true_and, Bool.and_true]
    congr 1; omega
  · rw [Nat.testBit_and, show 255 = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, decide_eq_false hi, Bool.and_false, Nat.testBit_lt_two_pow (lt_of_lt_of_le fld_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))]
theorem side_iff {w c s u t : ℕ} (h : side H w c s u t = true) : u ≠ s ∧ u ≠ t ∧ ∃ n, let R := (H >>> (512 * w)) % 2 ^ 512
    walk R t u n s = true ∨ walk R s t n u = true ∨ walk R u s n t = true := by
  unfold side at h
  simp only [force_eq, ne_iff, sel_eq] at h
  refine ⟨h.1, h.2.1, c >>> 2, ?_⟩
  have h := h.2.2
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem nx_eq {m j : ℕ} (h : j ≤ m) : nx m j = (j + 1) % (m + 1) := by
  unfold nx; rw [sel_eq]
  split_ifs with q
  · rw [beq_iff.mp q, Nat.mod_self]
  · have : j ≠ m := fun e => q (beq_iff.mpr e)
    rw [Nat.mod_eq_of_lt (by omega)]
theorem pv_eq {m j : ℕ} (h : j ≤ m) : pv m j ≤ m ∧ (pv m j + 1) % (m + 1) = j := by
  unfold pv; rw [sel_eq]
  split_ifs with q
  · rw [beq_iff.mp q]; exact ⟨le_refl _, Nat.mod_self _⟩
  · have : j ≠ 0 := fun e => q (beq_iff.mpr e)
    refine ⟨by show j - 1 ≤ m; omega, ?_⟩
    show (j - 1 + 1) % (m + 1) = j
    rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The data of an exit J do not occur in a triangulation of the sphere.** -/
theorem okJ_false (S : T.Sphere) (R : Real T τ D cost nn K H Z G s' φ) {e : ℕ} (ok : okJ K H e = true) : False := by
  have reg := S.toRegular
  unfold okJ at ok
  simp only [force_eq] at ok
  revert ok
  generalize Nat.mod e 32 = m
  generalize Nat.mod (Nat.shiftRight e 5) 32 = k
  generalize Nat.mod (Nat.shiftRight e 32) (Nat.shiftLeft 1 (Nat.mul 6 (Nat.add (Nat.add m k) 2))) = V
  generalize Nat.mod (Nat.shiftRight e 10) 32 = j
  generalize Nat.mod (Nat.shiftRight e 15) 128 = c1
  generalize Nat.mod (Nat.shiftRight e 22) 128 = c2
  intro ok
  unfold body at ok
  simp only [and2_iff'] at ok
  obtain ⟨m2, jm, ok⟩ := ok
  have m2 : 2 ≤ m := Nat.le_of_ble_eq_true m2
  have jm : j ≤ m := Nat.le_of_ble_eq_true jm
  obtain ⟨a1, a2, a3, U, a4, ok⟩ := path_ok m ok
  have A : ∀ q, sq (Nat.mod V 64) (Nat.shiftRight V 6) q = fi V q := fun q => by
    cases q with
    | zero => rfl
    | succ q => show fi (V >>> (6 * 1)) q = fi V (q + 1); rw [fi_shift, add_comm]
  have A0 : Nat.mod V 64 = fi V 0 := rfl
  simp only [A] at a1 a2 a3 a4 ok
  simp only [and2_iff', A0] at ok a2 a4
  obtain ⟨a5, side1, ok⟩ := ok
  obtain ⟨b1, b2, b3, U', b4, ok⟩ := path_ok k ok
  generalize hB : sq (fi V 0) (Nat.shiftRight V 6 >>> (6 * m)) = B at b1 b2 b3 ok
  have B0 : B 0 = fi V 0 := by rw [← hB]; rfl
  have B1 : B 1 = fi V (m + 1) := by
    rw [← hB]; show fi (V >>> 6 >>> (6 * m)) 0 = _
    rw [← Nat.shiftRight_add, show 6 + 6 * m = 6 * (m + 1) by ring, fi_shift, add_zero]
  have Bk : Nat.mod (Nat.shiftRight V 6 >>> (6 * m) >>> (6 * k)) 64 = B (k + 1) := by rw [← hB]; rfl
  have Bl : ∀ q, B q < 64 := fun q => by
    cases q with
    | zero => rw [B0]; exact fi_lt
    | succ q => rw [← hB]; exact fi_lt
  unfold fin at ok
  simp only [force_eq, Bk, and2_iff', beq_iff] at ok
  obtain ⟨b5, b6, side2⟩ := ok
  have b1 : ∀ q ≤ k, kn K (B q) (B (q + 1)) = true := fun q hq => by
    rcases Nat.lt_or_eq_of_le hq with h | rfl
    · exact b1 q h
    · exact b5
  have bt : ∀ z, (Nat.shiftLeft 1 (fi V 0)).testBit z = true ↔ z = fi V 0 := fun z => by
    show (1 <<< fi V 0).testBit z = true ↔ _
    rw [bit_one, decide_eq_true_eq]
  -- the labels of the route are different
  have dist : ∀ q q', q < q' → q' ≤ m → fi V q ≠ fi V q' := fun q q' h hq => by
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q' ≠ 0 by omega)
    cases q with
    | zero => exact fun e => by have := a2 q' (by omega); rw [(bt _).mpr e.symm] at this; exact absurd this (by simp)
    | succ q => exact a3 q q' (by omega) (by omega)
  have dist : ∀ q ≤ m, ∀ q' ≤ m, fi V q = fi V q' → q = q' := fun q hq q' hq' e => by
    rcases Nat.lt_trichotomy q q' with h | h | h
    · exact absurd e (dist q q' h hq')
    · exact h
    · exact absurd e.symm (dist q' q h hq)
  have edA : ∀ q ≤ m, kn K (fi V q) (fi V ((q + 1) % (m + 1))) = true := fun q hq => by
    rcases Nat.lt_or_eq_of_le hq with h | rfl
    · rw [Nat.mod_eq_of_lt (by omega)]; exact a1 q h
    · rw [Nat.mod_self]; exact a5
  have KA := fun q hq => kn_ok reg R fi_lt fi_lt (edA q hq)
  have KB := fun q hq => kn_ok reg R (Bl q) (Bl (q + 1)) (b1 q hq)
  have inj := R.part.inj
  -- the permutation
  set As := (List.range (m + 1)).map fun q => φ (fi V q) with hAs
  have len : As.length = m + 1 := by simp [hAs]
  have nd : As.Nodup := List.Nodup.map_on (fun q hq q' hq' e => by
    have hq := List.mem_range.mp hq; have hq' := List.mem_range.mp hq'
    exact dist q (by omega) q' (by omega) (inj _ _ (KA q (by omega)).1 (KA q' (by omega)).1 e)) List.nodup_range
  have get : ∀ q (h : q < As.length), As[q] = φ (fi V q) := fun q h => by simp [hAs]
  set σ := As.formPerm with hσ
  have nx1 : ∀ q ≤ m, σ (φ (fi V q)) = φ (fi V ((q + 1) % (m + 1))) := fun q hq => by
    rw [← get q (by omega), hσ, List.formPerm_apply_getElem As nd q (by omega), get]
    rw [len]
  have out : ∀ v, (∀ q ≤ m, φ (fi V q) ≠ v) → σ v = v := fun v hv => List.formPerm_apply_of_notMem fun h => by
    obtain ⟨q, hq, e⟩ := List.mem_map.mp h
    exact hv q (by have := List.mem_range.mp hq; omega) e
  obtain ⟨p, hp⟩ := pot S σ fun x hx => by
    by_cases h : ∃ q ≤ m, φ (fi V q) = x
    · obtain ⟨q, hq, rfl⟩ := h
      rw [nx1 q hq]; exact (KA q hq).2.2
    · exact absurd (out x fun q hq e => h ⟨q, hq, e⟩) hx
  -- two steps on the route lead to another vertex
  have two : ∀ q ≤ m, σ (φ (fi V ((q + 1) % (m + 1)))) ≠ φ (fi V q) := fun q hq e => by
    have l1 : (q + 1) % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have l2 : ((q + 1) % (m + 1) + 1) % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    rw [nx1 _ l1] at e
    have := dist _ l2 _ hq (inj _ _ (KA _ l2).1 (KA q hq).1 e)
    rcases Nat.lt_or_ge (q + 1) (m + 1) with h | h
    · rw [Nat.mod_eq_of_lt h] at this
      rcases Nat.lt_or_ge (q + 1 + 1) (m + 1) with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at this; omega
      · rw [show q + 1 + 1 = m + 1 by omega, Nat.mod_self] at this; omega
    · rw [show q + 1 = m + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at this; omega
  -- the value on the left side of the route
  have val : ∀ q ≤ m, p (φ (fi V q)) (φ (fi V ((q + 1) % (m + 1)))) = p (φ (fi V 0)) (φ (fi V 1)) := by
    intro q
    induction q with
    | zero => intro _; rw [Nat.mod_eq_of_lt (by omega)]
    | succ q ih =>
      intro hq
      have ih := ih (by omega)
      have n1 := nx1 q (by omega)
      have t2 := two q (by omega)
      have K1 := (KA q (by omega)).2.2
      rw [Nat.mod_eq_of_lt (show q + 1 < m + 1 by omega)] at ih n1 t2 K1
      rw [← ih]
      exact along reg hp n1 (nx1 (q + 1) hq) (fun e => t2 ((nx1 (q + 1) hq).trans e.symm)) K1 (KA (q + 1) hq).2.2
  generalize p (φ (fi V 0)) (φ (fi V 1)) = v0 at val
  -- what a side says at the vertex number `j` of the route
  have L0 : ¬ Lb G 0 := fun h => by have := (R.part.lt _ h).1; omega
  have sides : ∀ j ≤ m, ∀ c i o u, i ≤ m → (i + 1) % (m + 1) = j → o = (j + 1) % (m + 1) → Lb G u → T.edge (φ u) (φ (fi V j)) →
      (side H (fi V j) c (fi V i) u (fi V o) = true → p (φ (fi V j)) (φ u) = v0) ∧ (side H (fi V j) c (fi V o) u (fi V i) = true → p (φ u) (φ (fi V j)) = v0 - 1) := by
    intro j hj c i o u hi ij oj Lu Eu
    have om : o ≤ m := oj ▸ Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have n1 := nx1 i hi; have n2 := nx1 j hj; have t := two i hi
    have v1 := val i hi; have v2 := val j hj
    have K1 := (KA i hi).2.2; have K2 := (KA j hj).2.2
    rw [ij] at n1 t v1 K1
    rw [← oj] at n2 v2 K2
    have io : φ (fi V i) ≠ φ (fi V o) := fun e => t (n2.trans e.symm)
    have fl : ∀ z, T.edge z (φ (fi V j)) → z ≠ φ (fi V i) → z ≠ φ (fi V o) → p z (φ (fi V j)) = p (φ (fi V j)) z := fun z E h1 h2 =>
      flat hp E (fun e => h1 (σ.injective (e.trans n1.symm))) fun e => h2 (e.symm.trans n2)
    have tr := fun a b E => (hp a b E).1
    have rd := rd_ok R (fi V j)
    have hf : ∀ x, Lb G x ∨ x = 0 → (((H >>> (512 * fi V j)) % 2 ^ 512) >>> (8 * x)) &&& 255 = tf H x (fi V j) := fun x hx =>
      row_ok fi_lt (hx.elim (fun h => (R.part.lt x h).2) fun h => by omega)
    constructor
    · intro h
      obtain ⟨h1, h2, n, h3⟩ := side_iff h
      exact (side_ok reg hf rd tr v1 v2 fl (KA i hi).1 (KA o om).1 Lu h1 h2 L0 K1 Eu h3).1
    · intro h
      obtain ⟨h1, h2, n, h3⟩ := side_iff h
      refine (side_ok reg hf rd tr (v := v0 - 1) ?_ ?_ (fun z E a b => fl z E b a) (KA o om).1 (KA i hi).1 Lu h1 h2 L0 (reg.rev K2) Eu h3).2
      · rw [jump hp K2 n2 fun e => two j hj (by rw [← oj]; exact e), v2]
      · rw [jump hp K1 n1 fun e => t e, v1]
  -- the path starts on the left side
  have st : p (φ (B 0)) (φ (B 1)) = v0 := by
    have E := (KB 0 (by omega))
    rw [B0] at E ⊢
    refine (sides 0 (by omega) c1 m 1 (B 1) (le_refl _) (Nat.mod_self _) (by rw [Nat.mod_eq_of_lt (by omega)]) E.2.1 (reg.rev E.2.2)).1 ?_
    rw [B1]; exact side1
  -- and stays there
  have go : ∀ q ≤ k, p (φ (B q)) (φ (B (q + 1))) = v0 := by
    intro q
    induction q with
    | zero => intro _; exact st
    | succ q ih =>
      intro hq
      rw [← ih (by omega)]
      refine inner reg hp (out _ fun r hr e => ?_) (KB q (by omega)).2.2 (KB (q + 1) hq).2.2
      have e := inj _ _ (KA r hr).1 (KB q (by omega)).2.1 e
      have := b2 q (by omega)
      have u : U.testBit (B (q + 1)) = true := (a4 _).mpr (by
        rw [← e]
        cases r with
        | zero => exact Or.inl ((bt _).mpr rfl)
        | succ r => exact Or.inr ⟨r, by omega, rfl⟩)
      rw [u] at this; exact absurd this (by simp)
  have E := KB k (le_refl _)
  have en := go k (le_refl _)
  rw [b6] at E en side2
  obtain ⟨pm, pn⟩ := pv_eq jm
  have := (sides j jm c2 (pv m j) (nx m j) (B k) pm pn (nx_eq jm) E.1 E.2.2).2 side2
  linarith
end Lines.Gen.Cy

namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas
variable {N n : ℕ} {h : N = n + n} {Goal : Atlas N → Prop} {T : Atlas N} {D : ℕ} {cost : Fin N → ℕ}
/-- **The exits J** -/
theorem ex_cyc {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (S : T.Sphere) (ex : ExOk h Goal X T D cost) : ExOk h Goal (exitJ X) T D cost := fun E t o K H Z G s φ ok R => by
  unfold exitJ at ok
  rw [sel_eq] at ok
  split_ifs at ok
  · exact (Cy.okJ_false S R ok).elim
  · exact ex _ _ _ _ _ _ _ _ _ ok R
end Lines.Gen
end
#print axioms Lines.Gen.ex_cyc

import Lines.MainDef

/-! # Optimality of `n` lines from the parts of the proof

`OpenL` has one field for each part; `OpenL.end`: every set of `n` lines with coherence at most `c` has the property `G` (for example: is congruent to the reference). -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ}

/-! ## Renumbering -/

theorem tau_tau (h : N = n + n) (k : Fin N) : tau h (tau h k) = k := flipLabel_flipLabel h k

theorem Comm.refl (h : N = n + n) : Comm h (Equiv.refl _) := fun _ => rfl
theorem Comm.symm {h : N = n + n} {σ : Equiv.Perm (Fin N)} (s : Comm h σ) : Comm h σ.symm := fun k => by
  rw [Equiv.symm_apply_eq, s, Equiv.apply_symm_apply]
theorem Comm.trans {h : N = n + n} {σ ρ : Equiv.Perm (Fin N)} (s : Comm h σ) (r : Comm h ρ) : Comm h (σ.trans ρ) := fun k => by
  rw [Equiv.trans_apply, Equiv.trans_apply, s, r]

theorem lift_tau (h : N = n + n) (X : Fin n → V) (k : Fin N) : lift h X (tau h k) = -lift h X k := (lift_anti h X).neg k

/-- the first label of a line -/
def lab (h : N = n + n) (i : Fin n) : Fin N := ⟨i, by omega⟩

@[simp] theorem lab_val (h : N = n + n) (i : Fin n) : (lab h i).1 = i.1 := rfl
theorem tau_lt (h : N = n + n) {k : Fin N} (q : k.1 < n) : (tau h k).1 = k.1 + n := by rw [tau_val, if_pos q]
theorem tau_ge (h : N = n + n) {k : Fin N} (q : ¬ k.1 < n) : (tau h k).1 = k.1 - n := by rw [tau_val, if_neg q]
theorem tau_lab (h : N = n + n) (i : Fin n) : (tau h (lab h i)).1 = i.1 + n := tau_lt h i.2

theorem lift_lab (h : N = n + n) (X : Fin n → V) (i : Fin n) : lift h X (lab h i) = X i := by simp [lift, lab]

theorem lab_or (h : N = n + n) (k : Fin N) : ∃ i : Fin n, k = lab h i ∨ k = tau h (lab h i) := by
  by_cases q : k.1 < n
  · exact ⟨⟨k, q⟩, Or.inl rfl⟩
  · refine ⟨⟨k - n, by omega⟩, Or.inr (Fin.ext ?_)⟩
    rw [tau_lab]; simp only; omega

/-- two maps that respect the antipodes and agree on the first labels are equal -/
theorem ext_lab (h : N = n + n) {A B : Fin N → V} (a : ∀ k, A (tau h k) = -A k) (b : ∀ k, B (tau h k) = -B k) (e : ∀ i, A (lab h i) = B (lab h i)) : A = B := by
  funext k
  obtain ⟨i, rfl | rfl⟩ := lab_or h k
  · exact e i
  · rw [a, b, e]

/-- **A renumbered set `X, -X` belongs to the lines `pull h σ X`.** -/
theorem Comm.lift {h : N = n + n} {σ : Equiv.Perm (Fin N)} (s : Comm h σ) (X : Fin n → V) : Lines.lift h X ∘ σ = Lines.lift h (pull h σ X) :=
  ext_lab h (fun k => by simp only [Function.comp_apply]; rw [s, lift_tau]) (lift_tau h _) fun i => by rw [lift_lab]; rfl

theorem lab_inj (h : N = n + n) {i j : Fin n} (q : lab h i = lab h j) : i = j := Fin.ext (by simpa [lab] using congrArg Fin.val q)

theorem lab_ne_tau (h : N = n + n) (i j : Fin n) : lab h i ≠ tau h (lab h j) := fun q => by
  have v := congrArg Fin.val q
  rw [tau_lab, lab_val] at v
  have := i.2; omega

theorem SepL.of_lift (h : N = n + n) {c : ℝ} {X : Fin n → V} (s : Sep c (Lines.lift h X)) : SepL c X := by
  refine ⟨fun i => by rw [← lift_lab h X i]; exact s.1 _, fun i j ne => ?_⟩
  have e : lab h i ≠ lab h j := fun q => ne (lab_inj h q)
  have e' : lab h i ≠ tau h (lab h j) := lab_ne_tau h i j
  have a := s.2 _ _ e
  have b := s.2 _ _ e'
  rw [lift_lab, lift_lab] at a
  rw [lift_tau, inner_neg_right, lift_lab, lift_lab] at b
  exact abs_le.mpr ⟨by linarith, a⟩

theorem sepL_iff (h : N = n + n) {c : ℝ} (hc : -1 ≤ c) {X : Fin n → V} : SepL c X ↔ Sep c (Lines.lift h X) := ⟨fun s => s.lift h hc, fun s => .of_lift h s⟩

theorem SepL.pull {h : N = n + n} {c : ℝ} (hc : -1 ≤ c) {X : Fin n → V} (s : SepL c X) {σ : Equiv.Perm (Fin N)} (q : Comm h σ) : SepL c (Lines.pull h σ X) := by
  refine .of_lift h ?_
  rw [← q.lift X]
  exact (s.lift h hc).comp σ

/-! ## Congruence -/

theorem CongruentL.refl (X : Fin n → V) : CongruentL X X := ⟨.refl ℝ V, .refl _, fun _ => 1, fun _ => Or.inl rfl, fun i => by simp⟩

theorem CongruentL.trans {X Y Z : Fin n → V} (a : CongruentL X Y) (b : CongruentL Y Z) : CongruentL X Z := by
  obtain ⟨R, σ, ε, e, a⟩ := a
  obtain ⟨S, ρ, δ, d, b⟩ := b
  refine ⟨S.trans R, σ.trans ρ, fun i => ε i * δ (σ i), fun i => ?_, fun i => ?_⟩
  · rcases e i with e | e <;> rcases d (σ i) with d | d <;> simp [e, d]
  · rw [a, b, map_smul, smul_smul]; rfl

theorem CongruentL.symm {X Y : Fin n → V} (a : CongruentL X Y) : CongruentL Y X := by
  obtain ⟨R, σ, ε, e, a⟩ := a
  refine ⟨R.symm, σ.symm, fun i => ε (σ.symm i), fun i => e _, fun i => ?_⟩
  rw [a, map_smul, smul_smul, Equiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply]
  rcases e (σ.symm i) with q | q <;> simp [q]

theorem CongruentL.sepL {c : ℝ} {X Y : Fin n → V} (a : CongruentL Y X) (s : SepL c X) : SepL c Y := by
  obtain ⟨R, σ, ε, e, a⟩ := a
  have n1 : ∀ i, |ε i| = 1 := fun i => by rcases e i with q | q <;> simp [q]
  refine ⟨fun i => ?_, fun i j ne => ?_⟩
  · rw [a, norm_smul, Real.norm_eq_abs, n1, one_mul, LinearIsometryEquiv.norm_map]; exact s.1 _
  · rw [a, a, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map, abs_mul, abs_mul, n1, n1, one_mul, one_mul]
    exact s.2 _ _ (σ.injective.ne ne)

/-- the line of a label -/
def lineOf (h : N = n + n) (k : Fin N) : Fin n := ⟨if k.1 < n then k.1 else k.1 - n, by split <;> omega⟩
/-- the sign of a label -/
def signOf (n : ℕ) (k : Fin N) : ℝ := if k.1 < n then 1 else -1

theorem lift_eq (h : N = n + n) (X : Fin n → V) (k : Fin N) : lift h X k = signOf n k • X (lineOf h k) := by
  unfold lift signOf
  split <;> rename_i q
  · rw [one_smul]; congr 1; apply Fin.ext; simp [lineOf, q]
  · rw [neg_one_smul]; congr 2; apply Fin.ext; simp [lineOf, q]

theorem lineOf_tau (h : N = n + n) (k : Fin N) : lineOf h (tau h k) = lineOf h k := by
  apply Fin.ext
  have := k.2
  simp only [lineOf, tau_val]
  split_ifs <;> omega

theorem lineOf_lab (h : N = n + n) (i : Fin n) : lineOf h (lab h i) = i := by apply Fin.ext; simp [lineOf, lab]

/-- the permutation of the lines that belongs to a numbering of the points -/
def Comm.perm {h : N = n + n} {σ : Equiv.Perm (Fin N)} (s : Comm h σ) : Equiv.Perm (Fin n) where
  toFun i := lineOf h (σ (lab h i))
  invFun i := lineOf h (σ.symm (lab h i))
  left_inv i := by
    show lineOf h (σ.symm (lab h (lineOf h (σ (lab h i))))) = i
    obtain ⟨j, q | q⟩ := lab_or h (σ (lab h i))
    · have e : lineOf h (σ (lab h i)) = j := by rw [q, lineOf_lab]
      rw [e, ← q, Equiv.symm_apply_apply, lineOf_lab]
    · have e : lineOf h (σ (lab h i)) = j := by rw [q, lineOf_tau, lineOf_lab]
      have q' : lab h j = tau h (σ (lab h i)) := by rw [q, tau_tau]
      rw [e, q', ← s, Equiv.symm_apply_apply, lineOf_tau, lineOf_lab]
  right_inv i := by
    show lineOf h (σ (lab h (lineOf h (σ.symm (lab h i))))) = i
    obtain ⟨j, q | q⟩ := lab_or h (σ.symm (lab h i))
    · have e : lineOf h (σ.symm (lab h i)) = j := by rw [q, lineOf_lab]
      rw [e, ← q, Equiv.apply_symm_apply, lineOf_lab]
    · have e : lineOf h (σ.symm (lab h i)) = j := by rw [q, lineOf_tau, lineOf_lab]
      have q' : lab h j = tau h (σ.symm (lab h i)) := by rw [q, tau_tau]
      rw [e, q', s, Equiv.apply_symm_apply, lineOf_tau, lineOf_lab]

theorem Comm.congruent {h : N = n + n} {σ : Equiv.Perm (Fin N)} (s : Comm h σ) (X : Fin n → V) : CongruentL (Lines.pull h σ X) X := by
  refine ⟨.refl ℝ V, s.perm, fun i => signOf n (σ (lab h i)), fun i => ?_, fun i => ?_⟩
  · show signOf n (σ (lab h i)) = 1 ∨ signOf n (σ (lab h i)) = -1
    unfold signOf; split <;> simp
  · show Lines.lift h X (σ (lab h i)) = _
    rw [lift_eq]; rfl

/-! ## The mirror image -/

theorem AntiMap.flip {τ : Equiv.Perm (Fin N)} {T : Atlas N} (m : AntiMap τ T) : AntiMap τ T.flip where
  edge e := m.edge e
  turn e := m.turn e

theorem Seen.flip {h : N = n + n} {c0 : ℝ} {X : Fin n → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (S : Seen h c0 X T R g σ) :
    Seen h c0 X T.flip (fun x u => R u x) (fun x u => g u x) σ where
  toMetric := S.toMetric.flip S.reg
  reg := S.reg.flip
  map := S.map.flip
  R_anti e := S.R_anti e
  g_anti e := S.g_anti e
  comm := S.comm

theorem IsHullA.seen {h : N = n + n} {c0 : ℝ} {X : Fin n → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ} (H : IsHullA (tau h) T c0 (lift h X) R g) {σ : Equiv.Perm (Fin N)}
    (s : Comm h σ) : Seen h c0 X T R g σ where
  toMetric := H.toMetric
  reg := H.sphere.toRegular
  map := H.map
  R_anti := H.R_anti
  g_anti := H.g_anti
  comm := s

/-! ## The parts -/

theorem HullExistsA.hullL (H : HullExistsA N) (h : N = n + n) {c0 : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) : SHullL h c0 := fun X s t =>
  H c0 (lift h X) (tau h) h0 (lift_sphere h s.1) ((s.lift h (by linarith)).injective h1) t (lift_anti h X)

/-- `Tammes.SOut` (no points at all have the triangulation) implies the statement about lines. -/
theorem SOutL.of_all {h : N = n + n} {c0 : ℝ} (h0 : 0 ≤ c0) {l : List (Triple N)} (H : SOut c0 l) : SOutL h c0 l := fun X T R g σ s S =>
  H (lift h X) T R g σ (s.lift h (by linarith)) S.reg S.toMetric

theorem SOutL.of_anti {h : N = n + n} {c0 : ℝ} (h0 : 0 ≤ c0) {l : List (Triple N)} (H : SOutA c0 l) : SOutL h c0 l := fun X T R g σ s S =>
  H (lift h X) (tau h) T R g σ (s.lift h (by linarith)) (lift_anti h X) S.map S.reg S.toMetric

theorem SOutL.toEnd {h : N = n + n} {c0 c : ℝ} (hc : c ≤ c0) {l : List (Triple N)} (H : SOutL h c0 l) (G : (Fin n → V) → Prop) : SEndL h c0 c l G := fun X T R g σ s S q =>
  absurd q (H X T R g σ (s.mono hc) S)

/-- the neighbourhoods and local uniqueness give the end -/
theorem SNearsL.toEnd {h : N = n + n} {c0 c : ℝ} (hc : -1 ≤ c) {E : List (Fin N × Fin N)} {M : List (Triple N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} {X : Fin n → V}
    (H : SNearsL h c0 c E M ps del) (u : ∀ p ∈ ps, SUniqueL h c X E M p del) : SEndL h c0 c M fun Y => CongruentL Y X := fun Y T R g σ s S q => by
  obtain ⟨ρ, r, p, hp, near⟩ := H Y T R g σ s S q
  rw [r.lift] at near
  exact (r.congruent Y).symm.trans (u p hp _ (s.pull hc r) near)

theorem SUniqueL.mono {h : N = n + n} {c : ℝ} {X : Fin n → V} {E : List (Fin N × Fin N)} {M : List (Triple N)} {p : Fin N → Fin N → ℝ} {d e : ℝ}
    (H : SUniqueL h c X E M p e) (l : d ≤ e) : SUniqueL h c X E M p d := fun Z s m => H Z s ⟨fun q hq => (m.1 q hq).trans l, m.2⟩

theorem SSearchL.weaken {h : N = n + n} {c0 : ℝ} {P Q : Atlas N → Prop} {L : List (List (Triple N))} (H : SSearchL h c0 Q L) (k : ∀ T, P T → Q T) : SSearchL h c0 P L :=
  fun X T R g s H' p => H X T R g s H' (k T p)

/-- a condition with several cases, each with its own search -/
theorem SSearchL.or {h : N = n + n} {c0 : ℝ} {P Q : Atlas N → Prop} {L M : List (List (Triple N))} (a : SSearchL h c0 P L) (b : SSearchL h c0 Q M) :
    SSearchL h c0 (fun T => P T ∨ Q T) (L ++ M) := fun X T R g s H p => by
  rcases p with p | p
  · obtain ⟨l, hl, e⟩ := a X T R g s H p
    exact ⟨l, List.mem_append_left _ hl, e⟩
  · obtain ⟨l, hl, e⟩ := b X T R g s H p
    exact ⟨l, List.mem_append_right _ hl, e⟩

/-- **What the parts have to prove.** `L`: the triangulations that the search leaves; `G`: the conclusion, for example `CongruentL · X`. -/
structure OpenL (h : N = n + n) (c0 c : ℝ) (P : Atlas N → Prop) (L : List (List (Triple N))) (G : (Fin n → V) → Prop) : Prop where
  none : SNoneL (n + 1) c0
  hull : SHullL h c0
  facts : SFactsL h c0 P
  search : SSearchL h c0 P L
  fin : ∀ l ∈ L, SEndL h c0 c l G

/-- **The assembly** -/
theorem OpenL.end {h : N = n + n} {c0 c : ℝ} {P : Atlas N → Prop} {L : List (List (Triple N))} {G : (Fin n → V) → Prop} (H : OpenL h c0 c P L G) (hc : c ≤ c0)
    {Y : Fin n → V} (hY : SepL c Y) : G Y := by
  have h0 := hY.mono hc
  obtain ⟨T, R, g, m⟩ := H.hull Y h0 (sat_of_no_more_lines h H.none h0)
  obtain ⟨l, hl, σ, q, s | s⟩ := H.search Y T R g h0 m (H.facts Y T R g h0 m)
  · exact H.fin l hl Y T R g σ hY (m.seen q) s
  · exact H.fin l hl Y _ _ _ σ hY (m.seen q).flip s

/-- the usual form: one reference `X` with the triangulation `M`, all others are excluded -/
theorem OpenL.of_parts {h : N = n + n} {c0 c : ℝ} (h0 : 0 ≤ c0) (h1 : c0 < 1) (hc : c ≤ c0) (hc' : -1 ≤ c) {P : Atlas N → Prop} {M : List (Triple N)} {left : List (List (Triple N))}
    {E : List (Fin N × Fin N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} {X : Fin n → V}
    (none : SNoneL (n + 1) c0) (hull : HullExistsA N) (facts : SFactsL h c0 P) (search : SSearchL h c0 P (M :: left)) (out : ∀ l ∈ left, SOutL h c0 l)
    (near : SNearsL h c0 c E M ps del) (unique : ∀ p ∈ ps, SUniqueL h c X E M p del) : OpenL h c0 c P (M :: left) fun Y => CongruentL Y X where
  none := none
  hull := hull.hullL h h0 h1
  facts := facts
  search := search
  fin l hl := (List.mem_cons.mp hl).elim (fun e => by rw [e]; exact near.toEnd hc' unique) fun m => (out l m).toEnd hc _

end Lines
#print axioms Lines.OpenL.end
#print axioms Lines.OpenL.of_parts

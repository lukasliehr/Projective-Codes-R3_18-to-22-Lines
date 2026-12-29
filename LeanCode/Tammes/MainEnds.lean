import Tammes.MainRun
import Tammes.CertHull
import Tammes.MainCase

/-! # The two ends of a chain of boxes

A chain of boxes leads from the box without bounds to a last box `X'` (`Chain`, proved in the file on `run`).
* `start`: the box without bounds contains every configuration with the triangulation `t`.
* `out_of_chain`: if the last box is empty, the triangulation is excluded (`SOut`).
* `near_of_chain`: if the last box is inside the neighbourhood of the reference (`endOK`), the triangulation leads to the neighbourhood (`SNear`).

Generic in the number `N` of points, the size `del` of the neighbourhood, the edges and the table of products. -/

noncomputable section
namespace Tammes.CertK
open Hull27 Gen
open scoped RealInnerProductSpace

variable {N : ℕ} {c0 : ℝ} {t : List (Triple N)} {X X' : ℕ} {Y : Fin N → V} {σ : Equiv.Perm (Fin N)}

/-- every configuration in the box `X` is, with another numbering, in the box `X'` -/
def Chain (c0 : ℝ) (t : List (Triple N)) (X X' : ℕ) : Prop := ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → Rz c0 t X Y σ → ∃ σ', Rz c0 t X' Y σ'

theorem Chain.trans {X'' : ℕ} (a : Chain c0 t X X') (b : Chain c0 t X' X'') : Chain c0 t X X'' := fun Y σ s h => by
  obtain ⟨σ', h'⟩ := a Y σ s h; exact b Y σ' s h'

section
attribute [local irreducible] CertK.put fld ix low high InX
/-- A cut without exclusion: the coordinate of the side `u v` is at most, or at least, `cut / 1024`. -/
theorem Rz.cut (h : Rz c0 t X Y σ) {u v : Fin N} (hd : (u, v) ∈ darts t) {cut : ℕ} (hc : cut < 4096) :
    Rz c0 t (CertK.put X (ix u v) (low (fld X (ix u v)) cut)) Y σ ∨ Rz c0 t (CertK.put X (ix u v) (high (fld X (ix u v)) cut)) Y σ := by
  have hx : InF (fld X (ix u v)) (xc c0 ⟪(Y ∘ σ) u, (Y ∘ σ) v⟫) := by
    obtain ⟨_, _, _, _, _, _, B⟩ := h
    exact inX_iff.mp B u v hd
  exact (inF_split hc hx).imp (fun k => h.put hd (low_lt hc) k) (fun k => h.put hd (high_lt (fld_lt _ _) hc) k)
end

/-! ### The start -/
theorem ix_lt' {u v : ℕ} (h : u ≠ v) (hu : u < N) (hv : v < N) : ix u v < N * (N - 1) / 2 := by
  have key : ∀ {a b : ℕ}, a < b → b < N → b * (b - 1) / 2 + a < N * (N - 1) / 2 := by
    intro a b ab bN
    have e : (b + 1) * b / 2 = b * (b - 1) / 2 + b := by
      have : (b + 1) * b = b * (b - 1) + 2 * b := by
        cases b with
        | zero => rfl
        | succ b => simp only [Nat.add_sub_cancel]; ring
      rw [this, Nat.add_mul_div_left _ _ (by norm_num)]
    have m : (b + 1) * b / 2 ≤ N * (N - 1) / 2 := Nat.div_le_div_right (Nat.mul_le_mul bN (by omega))
    omega
  unfold ix
  by_cases c : u < v
  · have : Nat.blt u v = true := by simpa using c
    rw [this]; exact key c hv
  · have : Nat.blt u v = false := Bool.eq_false_iff.mpr fun h => c (by simpa using h)
    rw [this]; exact key (by omega) hu

theorem inF_root {x : ℝ} (h : 0 ≤ x) : InF 12582912 x := by
  refine ⟨?_, Or.inl (by norm_num)⟩
  norm_num; exact h

/-- **The box without bounds contains every configuration with the triangulation `t`.** -/
theorem start (h1 : c0 < 1) (h : rootOK N X = true) (s : Sep c0 Y) {T : Atlas N} {R g : Fin N → Fin N → ℝ} (r : T.Regular) (m : Metric T c0 Y R g) (S : Shows T σ t) :
    Rz c0 t X Y σ := by
  have fd : ∀ {u v : Fin N}, u ≠ v → InF (fld X (ix u v)) (xc c0 ⟪(Y ∘ σ) u, (Y ∘ σ) v⟫) := by
    intro u v ne
    have a := all_iff.mp h (ix u v) (ix_lt' (fun e => ne (Fin.ext e)) u.2 v.2)
    rw [Nat.eq_of_beq_eq_true a]
    exact inF_root (xc_nonneg h1 (s.2 _ _ (σ.injective.ne ne)))
  refine ⟨T, R, g, r, m, S, fun f hf => ?_⟩
  have k := S.tri f hf
  exact ⟨fd fun e => r.ne k.xu (congrArg σ e), fd fun e => r.ne k.uy (congrArg σ e), fd fun e => r.ne k.yx (congrArg σ e)⟩

/-- the configurations with the triangulation `M` have the triangulation `t`, with another numbering or after a reflection -/
def Same (M t : List (Triple N)) : Prop := ∀ (T : Atlas N) (σ : Equiv.Perm (Fin N)), Shows T σ M → ∃ σ', Shows T σ' t ∨ Shows T.flip σ' t
theorem Same.refl (t : List (Triple N)) : Same t t := fun _ σ h => ⟨σ, Or.inl h⟩

theorem Same.start {M : List (Triple N)} (e : Same M t) (h1 : c0 < 1) (h : rootOK N X = true) (s : Sep c0 Y) {T : Atlas N} {R g : Fin N → Fin N → ℝ} (r : T.Regular)
    (m : Metric T c0 Y R g) (S : Shows T σ M) : ∃ σ', Rz c0 t X Y σ' := by
  obtain ⟨σ', S' | S'⟩ := e T σ S
  · exact ⟨σ', CertK.start h1 h s r m S'⟩
  · exact ⟨σ', CertK.start h1 h s r.flip (m.flip r) S'⟩

/-- `x y z` is a triple of the list, up to rotation -/
def rotB (t : List (Triple N)) (x y z : Fin N) : Bool := decide ((x, y, z) ∈ t ∨ (z, x, y) ∈ t ∨ (y, z, x) ∈ t)
theorem rotB_tri {T : Atlas N} (S : Shows T σ t) {x y z : Fin N} (h : rotB t x y z = true) : T.Tri (σ x) (σ y) (σ z) := by
  rcases of_decide_eq_true h with h | h | h
  · exact S.tri _ h
  · exact (S.tri _ h).rot
  · exact (S.tri _ h).rot.rot

/-! ### The end of an exclusion -/
/-- **If the last box of a chain is empty, the triangulation is excluded.** -/
theorem out_of_chain (h1 : c0 < 1) (h : rootOK N X = true) (chain : Chain c0 t X X') (last : ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → ¬ Rz c0 t X' Y σ) :
    SOut c0 t := fun Y _ _ _ σ s r m S => by
  obtain ⟨σ', k⟩ := chain Y σ s (start h1 h s r m S)
  exact last Y σ' s k

/-- the same for map number `k` of the list of the search; `F` is its code -/
theorem out_of_chain_hull {nv : ℕ} [NeZero nv] (h1 : c0 < 1) (h : rootOK nv X = true) {HH k F : ℕ} (hF : F = conv (fc nv) (hullAt (24 * fc nv) HH k))
    (chain : Chain c0 (triples nv F) X X') (last : ∀ (Y : Fin nv → V) (σ : Equiv.Perm (Fin nv)), Sep c0 Y → ¬ Rz c0 (triples nv F) X' Y σ) :
    SOut c0 (mapOf nv (hullAt (24 * fc nv) HH k)) := by
  rw [← triples_conv, ← hF]; exact out_of_chain h1 h chain last

/-- one list of steps; long lists are cut into pieces, `Chain.trans` joins them -/
theorem chain_of_run {nv : ℕ} [NeZero nv] {T : Tb} {D : Db} {F : ℕ}
    (one : ∀ C Z, oneB T D nv F C Z = true → ∀ (Y : Fin nv → V) s, Sep c0 Y → ¬ Rz c0 (triples nv F) Z Y s) {Aut : List (ℕ × ℕ × ℕ)}
    (auts : autsOK nv (2 * nv - 4) F Aut = true) {l : List Stp} (hr : run T D nv (2 * nv - 4) F (Aut.map Prod.fst) l X X' = true) : Chain c0 (triples nv F) X X' :=
  run_sound one auts hr

/-- **A list of steps and one last certificate exclude the triangulation**, for any tables with the statement `one` on single certificates -/
theorem out_of_run {nv : ℕ} [NeZero nv] {T : Tb} {D : Db} {F : ℕ} (h1 : c0 < 1)
    (one : ∀ C Z, oneB T D nv F C Z = true → ∀ (Y : Fin nv → V) s, Sep c0 Y → ¬ Rz c0 (triples nv F) Z Y s) {Aut : List (ℕ × ℕ × ℕ)}
    (auts : autsOK nv (2 * nv - 4) F Aut = true) (h : rootOK nv X = true) {l : List Stp} (hr : run T D nv (2 * nv - 4) F (Aut.map Prod.fst) l X X' = true) {C : ℕ}
    (hC : oneB T D nv F C X' = true) : SOut c0 (triples nv F) :=
  out_of_chain h1 h (run_sound one auts hr) (one C X' hC)

/-! ### The end at the reference -/
/-- the field `f` of a side: all inner products are within `dn / dd` of `tp / 10 ^ 24`; `c0 = cn / cd` -/
def inside (cn cd tp dn dd : ℤ) (f : ℕ) : Bool :=
  decide (f / 4096 ≠ 3072 ∧ (tp * dd - dn * 10 ^ 24) * (1024 * cd) ≤ (1024 * cn - (cd - cn) * ((f / 4096 : ℕ) : ℤ)) * (10 ^ 24 * dd) ∧
    (1024 * cn - (cd - cn) * ((f % 4096 : ℕ) : ℤ)) * (10 ^ 24 * dd) ≤ (tp * dd + dn * 10 ^ 24) * (1024 * cd))

theorem inside_ok {cn cd tp dn dd : ℤ} {f : ℕ} (hd : 0 < cd) (hn : cn < cd) (dd0 : 0 < dd) (h : inside cn cd tp dn dd f = true) {p : ℝ}
    (k : InF f (xc ((cn : ℝ) / cd) p)) : |p - (tp : ℝ) / 10 ^ 24| ≤ (dn : ℝ) / dd := by
  obtain ⟨ne, a, b⟩ := of_decide_eq_true h
  obtain ⟨k1, k2⟩ := k
  replace k2 := k2.resolve_left ne
  clear ne
  generalize f / 4096 = hi at a k2
  generalize f % 4096 = lo at b k1
  have hd' : (0 : ℝ) < cd := by exact_mod_cast hd
  have hn' : (0 : ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast hn
                                     linarith
  have dd' : (0 : ℝ) < dd := by exact_mod_cast dd0
  have e : xc ((cn : ℝ) / cd) p = (cn - cd * p) / (cd - cn) := by unfold xc; field_simp
  rw [e] at k1 k2
  have k1' : (lo : ℝ) * (cd - cn) ≤ 1024 * (cn - cd * p) := by rw [← mul_div_assoc, le_div_iff₀ hn'] at k1; exact k1
  have k2' : 1024 * (cn - cd * p) ≤ (hi : ℝ) * (cd - cn) := by rw [← mul_div_assoc, div_le_iff₀ hn'] at k2; exact k2
  have a' : ((tp : ℝ) * dd - dn * 10 ^ 24) * (1024 * cd) ≤ (1024 * cn - (cd - cn) * (hi : ℝ)) * (10 ^ 24 * dd) := by exact_mod_cast a
  have b' : (1024 * cn - (cd - cn) * (lo : ℝ)) * (10 ^ 24 * dd) ≤ ((tp : ℝ) * dd + dn * 10 ^ 24) * (1024 * cd) := by exact_mod_cast b
  have q : (0 : ℝ) < 10 ^ 24 * dd := by positivity
  have u1 : ((tp : ℝ) * dd - dn * 10 ^ 24) * (1024 * cd) ≤ p * (10 ^ 24 * dd) * (1024 * cd) := by
    refine a'.trans ((mul_le_mul_of_nonneg_right (?_ : _ ≤ 1024 * cd * p) q.le).trans (le_of_eq (by ring))); linarith
  have u2 : p * (10 ^ 24 * dd) * (1024 * cd) ≤ ((tp : ℝ) * dd + dn * 10 ^ 24) * (1024 * cd) := by
    refine le_trans ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (?_ : 1024 * cd * p ≤ _) q.le)) b'; linarith
  have v1 := le_of_mul_le_mul_right u1 (by positivity)
  have v2 := le_of_mul_le_mul_right u2 (by positivity)
  have e1 : (dn : ℝ) / dd = dn * 10 ^ 24 / (10 ^ 24 * dd) := by field_simp
  have e2 : p - (tp : ℝ) / 10 ^ 24 = (p * (10 ^ 24 * dd) - tp * dd) / (10 ^ 24 * dd) := by field_simp
  rw [e1, e2, abs_div, abs_of_pos q]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) q.le

/-- `x y` is a side of a triple of the list -/
def sideB (t : List (Triple N)) (x y : Fin N) : Bool := t.any fun f => decide ((x, y) = (f.1, f.2.1) ∨ (x, y) = (f.2.1, f.2.2) ∨ (x, y) = (f.2.2, f.1))

/-- The box `X` lies in the neighbourhood of the reference with the edges `E`, the triangles `M` and the inner products `tp / 10 ^ 24`: `ρ` leads from the labels of the
reference to those of the box. -/
def endOK (t : List (Triple N)) (E : List (Fin N × Fin N)) (M : List (Triple N)) (cn cd : ℤ) (tp : Fin N → Fin N → ℤ) (dn dd : ℤ) (ρ : Fin N → Fin N) (X : ℕ) : Bool :=
  decide (0 < cd ∧ cn < cd ∧ 0 < dd) && decide (Function.Injective ρ) &&
  ((M.all fun f => rotB t (ρ f.1) (ρ f.2.1) (ρ f.2.2)) || (M.all fun f => rotB t (ρ f.2.1) (ρ f.1) (ρ f.2.2))) &&
  E.all fun e => sideB t (ρ e.1) (ρ e.2) && inside cn cd (tp e.1 e.2) dn dd (fld X (ix (ρ e.1) (ρ e.2)))

theorem sideB_in {y : Fin N → V} (h : InX c0 t X y) {u v : Fin N} (k : sideB t u v = true) : InF (fld X (ix u v)) (xc c0 ⟪y u, y v⟫) := by
  obtain ⟨f, hf, e⟩ := List.any_eq_true.mp k
  rcases of_decide_eq_true e with e | e | e <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  · exact (h f hf).1
  · exact (h f hf).2.1
  · exact (h f hf).2.2

/-- **A box in the neighbourhood of the reference.** -/
theorem Rz.near {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} {ρ : Fin N → Fin N} (hc : c0 = (cn : ℝ) / cd)
    (h : endOK t E M cn cd tp dn dd ρ X = true) (k : Rz c0 t X Y σ) :
    ∃ τ : Equiv.Perm (Fin N), Near E M (fun i j => (tp i j : ℝ) / 10 ^ 24) ((dn : ℝ) / dd) (Y ∘ τ) := by
  unfold endOK at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨hd, hn, dd0⟩ := of_decide_eq_true h1
  have inj : Function.Injective ρ := of_decide_eq_true h2
  obtain ⟨T, R, g, r, m, S, B⟩ := k
  refine ⟨(Equiv.ofBijective ρ (Finite.injective_iff_bijective.mp inj)).trans σ, fun e he => ?_, ?_⟩
  · obtain ⟨a, b⟩ := h4 e he
    have := sideB_in B a
    rw [hc] at this
    exact inside_ok hd hn dd0 b this
  · obtain ⟨e, he, o⟩ := m.ori
    rcases h3 with h3 | h3
    · refine ⟨e, he, fun f hf => ?_⟩
      have k := rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this; exact this
    · refine ⟨-e, by rcases he with rfl | rfl <;> norm_num, fun f hf => ?_⟩
      have k := rotB_tri S (h3 f hf)
      have := o _ _ k.xu
      rw [k.a.next] at this
      show 0 < -e * det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2)))
      have q : det3 (Y (σ (ρ f.1))) (Y (σ (ρ f.2.1))) (Y (σ (ρ f.2.2))) = - det3 (Y (σ (ρ f.2.1))) (Y (σ (ρ f.1))) (Y (σ (ρ f.2.2))) := by unfold det3; ring
      rw [q]; linarith

/-- **If the last box of a chain is in the neighbourhood of the reference, the triangulation leads to this neighbourhood.** -/
theorem near_of_chain {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd : ℤ} {tp : Fin N → Fin N → ℤ} {dn dd : ℤ} {ρ : Fin N → Fin N} (hc : c0 = (cn : ℝ) / cd)
    {del : ℝ} (hd : del = (dn : ℝ) / dd) {p : Fin N → Fin N → ℝ} (hp : ∀ i j, p i j = (tp i j : ℝ) / 10 ^ 24) (h1 : c0 < 1) (same : Same M t) (h : rootOK N X = true) (chain : Chain c0 t X X') (last : endOK t E M cn cd tp dn dd ρ X' = true) {c : ℝ} (cc : c ≤ c0) :
    SNear c0 c E M p del := fun Y _ _ _ _ s r m S => by
  obtain rfl : p = fun i j => (tp i j : ℝ) / 10 ^ 24 := funext fun i => funext fun j => hp i j
  obtain ⟨σ', k⟩ := same.start h1 h (s.mono cc) r m S
  obtain ⟨σ'', k⟩ := chain Y σ' (s.mono cc) k
  rw [hd]; exact k.near hc last

/-- The same for several references with the same triangulation: every configuration leads to one of the last boxes `Xs`, and each of them is in one of the neighbourhoods. -/
theorem nears_of_chains {E : List (Fin N × Fin N)} {M : List (Triple N)} {cn cd : ℤ} {dn dd : ℤ} (hc : c0 = (cn : ℝ) / cd) {del : ℝ} (hd : del = (dn : ℝ) / dd)
    (h1 : c0 < 1) (same : Same M t) (h : rootOK N X = true) {Xs : List ℕ} {ps : List (Fin N → Fin N → ℝ)}
    (chain : ∀ (Y : Fin N → V) (σ : Equiv.Perm (Fin N)), Sep c0 Y → Rz c0 t X Y σ → ∃ X' ∈ Xs, ∃ σ', Rz c0 t X' Y σ')
    (last : ∀ X' ∈ Xs, ∃ p ∈ ps, ∃ (tp : Fin N → Fin N → ℤ) (ρ : Fin N → Fin N), (∀ i j, p i j = (tp i j : ℝ) / 10 ^ 24) ∧ endOK t E M cn cd tp dn dd ρ X' = true) {c : ℝ} (cc : c ≤ c0) :
    SNears c0 c E M ps del := fun Y _ _ _ _ s r m S => by
  obtain ⟨σ', k⟩ := same.start h1 h (s.mono cc) r m S
  obtain ⟨X', hX, σ'', k⟩ := chain Y σ' (s.mono cc) k
  obtain ⟨p, ht, tp, ρ, hp, l⟩ := last X' hX
  obtain ⟨τ, n⟩ := k.near hc l
  obtain rfl : p = fun i j => (tp i j : ℝ) / 10 ^ 24 := funext fun i => funext fun j => hp i j
  exact ⟨τ, _, ht, by rw [hd]; exact n⟩

end Tammes.CertK
#print axioms Tammes.CertK.near_of_chain
#print axioms Tammes.CertK.nears_of_chains
#print axioms Tammes.CertK.out_of_chain_hull
#print axioms Tammes.CertK.out_of_run
#print axioms Tammes.CertK.Rz.cut

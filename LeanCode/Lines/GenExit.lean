import Lines.GenExitK
import Lines.GenAny

/-! # Typed exits of the search: soundness

`unitT_ok`: like `unit_ok` for `okT`; the exits `X` of the other types are sound if each of them is impossible in a real state. `okPr_sound`: the exit by other prices. -/

noncomputable section
open Finset
open scoped Classical
namespace Lines.Gen
open Tammes Hull27 Hull27.Atlas Lines.Pair
variable {N n : ℕ} {T : Atlas N} {M E len Z0 G0 : ℕ} {C C' : Cls} {Goal : Prop} [NeZero N] {h : N = n + n} {D : ℕ} {cost cost' : Fin N → ℕ} {K H Z G s : ℕ} {φ : ℕ → Fin N}

theorem isMapT_ok {full₀ e : ℕ} (q : Quo T (tau h)) (n31 : n ≤ 31) (hf : full₀ = (2 ^ (2 * n) - 1) <<< 2) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (R₀ : Real T (tau h) D cost n K H Z G s φ)
    (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true) (ok : isMapT n full₀ M len e H G = true) :
    ∃ m < len, ∃ σ, Comm h σ ∧ Shows T σ (full h (triQ N n (mapF n M m))) := by
  have ok' : Tammes.FaceK.and2 (Nat.blt (e % 1048576) len) (isMap n full₀ (mapF n M (e % 1048576)) 1 (Nat.shiftLeft (Nat.shiftRight e 20) 12) H G) = true := by
    unfold isMapT at ok; simp only [fc] at ok; exact ok
  rw [and2_iff'] at ok'
  obtain ⟨a, b⟩ := ok'
  have hm : e % 1048576 < len := by simpa [Nat.blt_eq] using a
  have e0 : ∀ m < 1, mapF n (mapF n M (e % 1048576)) m = mapF n M (e % 1048576) := fun m hm => by
    obtain rfl : m = 0 := by omega
    unfold mapF
    exact (congrArg (fun t => t % _) Nat.shiftRight_zero).trans (Nat.mod_mod _ _)
  obtain ⟨m, h1, σ, c, S⟩ := isMap_ok h q n31 hf deg R₀ (fun m hm' => by rw [e0 m hm']; exact good _ hm) b
  rw [e0 m h1] at S
  exact ⟨_, hm, σ, c, S⟩

/-- **Soundness of a unit with typed exits** -/
theorem unitT_ok (V : Env T (tau h) C cost n) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (good : ∀ m < len, distinct 0 (dcode (full h (triQ N n (mapF n M m)))) = true)
    (goal : ∀ m < len, ∀ σ, Comm h σ → Shows T σ (full h (triQ N n (mapF n M m))) → Goal) {X : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hX : ∀ t o K H Z G s φ, X t o K H Z G s = true → Real T (tau h) C.D cost n K H Z G s φ → Goal) {cs : List Cut} {L : List ℕ} {A : Ag}
    (u : unit C (okT n C.full M len E cs X) L A = true) (dead : ∀ c ∈ cs, Dead T (tau h) C.D cost n Goal (cutA c)) : Dead T (tau h) C.D cost n Goal A := by
  refine search_ok V (fun i K H Z G s φ ok R => ?_) u
  unfold okT at ok
  rw [sel_eq, sel_eq] at ok
  split_ifs at ok
  · obtain ⟨m, hm, σ, h1, h2⟩ := isMapT_ok V.q V.n31 V.full deg R good ok
    exact goal m hm σ h1 h2
  · exact hX _ _ _ _ _ _ _ _ ok R
  · obtain ⟨c, hc, e⟩ := anyCut_ok ok
    exact dead c hc (by rw [e]; exact Or.inl ⟨φ, R⟩)

theorem Ctx.unitT (X : Ctx h T C cost M len Z0 G0 Goal) {W : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hW : ∀ t o K H Z G s φ, W t o K H Z G s = true → Real T (tau h) C.D cost n K H Z G s φ → Goal) {cs : List Cut} {L : List ℕ} {A : Ag}
    (u : Gen.unit C (okT n C.full M len E cs W) L A = true) (d : X.Ds cs) : X.D A :=
  unitT_ok X.env X.deg X.good X.goal hW u (Ds.mem d)

/-! ## Other prices -/

theorem clr_bit (G p : ℕ) : (clrG G).testBit p = (G.testBit p && !decide (320 ≤ p ∧ p < 384)) := by
  unfold clrG
  rw [sub_bit, show Nat.shiftLeft 18446744073709551615 320 = (2 ^ 64 - 1) <<< 320 from rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  congr 2
  by_cases a : 320 ≤ p <;> by_cases b : p < 384 <;> simp [a, b] <;> omega
theorem clr_same {p : ℕ} (hp : p < 320 ∨ 384 ≤ p) : (clrG G).testBit p = G.testBit p := by
  rw [clr_bit]; have : ¬ (320 ≤ p ∧ p < 384) := by omega
  simp [this]
theorem clr_Lb : Lb (clrG G) = Lb G := by
  funext x; unfold Lb
  exact propext (and_congr_right fun hx => by rw [clr_same (by omega)])
theorem clr_dig {x : ℕ} (hx : x < 64) : dig (clrG G) x = dig G x := dig_congr hx fun i hi => clr_same (by omega)

/-- the same state with no star paid, for any other costs -/
theorem Real.clr (R : Real T (tau h) D cost n K H Z G s φ) : Real T (tau h) D cost' n K H Z (clrG G) 0 φ where
  part := by rw [clr_Lb]; exact R.part
  top := by rw [clr_Lb]; exact R.top
  kv := R.kv
  rooms := fun j hj y hy => by
    rw [show fd D (clrG G) y = fd D G y by unfold fd; rw [clr_dig hy]]; exact R.rooms j hj y hy
  dg x hx := by rw [clr_dig hx, clr_Lb]; exact R.dg x hx
  dga x hx := by rw [clr_dig hx, clr_dig (anti_lt hx)]; exact R.dga x hx
  num d hd j hj b := by
    rw [clr_same (by omega)] at b
    have := R.num d hd j hj b
    have e : ((range 64).filter fun x => dig (clrG G) x = d) = (range 64).filter fun x => dig G x = d := filter_congr fun x hx => by rw [clr_dig (mem_range.mp hx)]
    rw [e]; exact this
  pm x hx := by
    have := anti_lt hx
    rw [clr_bit, clr_bit]
    have a : 320 ≤ 320 + anti x ∧ 320 + anti x < 384 := by omega
    have b : 320 ≤ 320 + x ∧ 320 + x < 384 := by omega
    simp [a, b]
  paid := by simp

/-- **A state that is closed by other prices is impossible.** -/
theorem okPr_sound (V : Env T (tau h) C' cost' n) (hD : C'.D = C.D) {W : ℕ} (ok : okPr C' W K H Z G = true) (R : Real T (tau h) C.D cost n K H Z G s φ) : False :=
  search_ok (Goal := False) V (fun _ _ _ _ _ _ _ h _ => absurd h (by simp)) ok (Or.inl ⟨φ, by rw [hD]; exact R.clr⟩)

end Lines.Gen
#print axioms Lines.Gen.unitT_ok
#print axioms Lines.Gen.okPr_sound

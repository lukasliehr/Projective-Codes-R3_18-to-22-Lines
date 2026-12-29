import Tammes.CertSound

/-! # Tile bounds from a packed table

A list of rows `(f0, f1, f2, M)` of integers is compared with one table in one evaluation of the kernel (packed tables and lanes of Tammes/CertKernel.lean). -/

namespace Tammes.CertK
open FaceK (force and2)

abbrev Side := ℤ × ℤ × ℤ × ℤ
abbrev Row := Side × Side × Side × ℤ

/-- the coefficients `n, q, |b|` and the sign of `b` in the format of an edge field -/
def enc (f : Side) : ℕ := f.2.1.natAbs + 1024 * f.2.2.1.natAbs + 1048576 * f.2.2.2.natAbs + if f.2.2.2 < 0 then 0 else 1073741824

/-- the packed comparison -/
noncomputable def rowK (T : Tb) (W0 e0 W1 e1 W2 e2 : ℕ) (M : ℤ) : Bool :=
  sd T.a W0 e0 1 fun S0 A0 => sd T.b W1 e1 1 fun S1 A1 => sd T.c W2 e2 1 fun S2 A2 => force (Nat.add A0 (Nat.add A1 A2)) fun A =>
  force (Int.toNat (Int.add M (Int.ofNat (Nat.mul 262144 A)))) fun m =>
  and2 (Nat.ble A 4095) (and2 (Nat.ble m 2147483647) (and2 (decide (Int.ofNat m = Int.add M (Int.ofNat (Nat.mul 262144 A)))) (le T.one (Nat.add S0 (Nat.add S1 S2)) m)))

noncomputable def rowOK (T : Tb) (r : Row) : Bool :=
  and2 (decide (cof r.1.1.natAbs (enc r.1) 1 = r.1 ∧ cof r.2.1.1.natAbs (enc r.2.1) 1 = r.2.1 ∧ cof r.2.2.1.1.natAbs (enc r.2.2.1) 1 = r.2.2.1))
    (rowK T r.1.1.natAbs (enc r.1) r.2.1.1.natAbs (enc r.2.1) r.2.2.1.1.natAbs (enc r.2.2.1) r.2.2.2)

noncomputable def rowsOK (T : Tb) (L : List Row) : Bool := List.rec (motive := fun _ => Bool) true (fun r _ ih => and2 (rowOK T r) ih) L

variable {c0 : ℝ} {n : ℕ} {l : List ℕ} {T : Tb}
theorem force_nat {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := rfl

theorem row_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) {r : Row} (hr : rowOK T r = true) : TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  obtain ⟨f0, f1, f2, M⟩ := r
  unfold rowOK at hr
  rw [and2_iff, decide_eq_true_iff] at hr
  obtain ⟨⟨e0, e1, e2⟩, hr⟩ := hr
  unfold rowK at hr
  rw [sd_eq, sd_eq, sd_eq] at hr
  simp only [force_nat, and2_iff] at hr
  obtain ⟨a, b, c, d⟩ := hr
  have key := fun r hr i0 i1 i2 hi => face_nodes h t (Nat.le_of_ble_eq_true a) (Nat.le_of_ble_eq_true b) d (r := r) (i0 := i0) (i1 := i1) (i2 := i2) hr hi
  simp only at e0 e1 e2 key ⊢
  rw [e0, e1, e2] at key
  have c' := of_decide_eq_true c
  have N {W e : ℕ} {f : Side} (h : cof W e 1 = f) : 0 ≤ f.2.1 ∧ 0 ≤ f.2.2.1 := by
    rw [← h]; exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩
  refine g f0 f1 f2 M (N e0).1 (N e1).1 (N e2).1 (N e0).2 (N e1).2 (N e2).2 fun r hr i0 i1 i2 hi => (key r hr i0 i1 i2 hi).trans (le_of_eq ?_)
  have : ∀ x : ℤ, ∀ A : ℕ, x = Int.add M (Int.ofNat (Nat.mul 262144 A)) → x - 262144 * (A : ℤ) = M := fun x A h => by
    rw [h]; show M + ((262144 * A : ℕ) : ℤ) - _ = M; push_cast; ring
  exact this _ _ c'

/-- **All rows of a list.** -/
theorem rows_sound (g : Grid c0 n l) (h : Small n l) (t : TbOk n l T) {L : List Row} (hL : rowsOK T L = true) : ∀ r ∈ L, TileBound c0 r.1 r.2.1 r.2.2.1 r.2.2.2 := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a L ih =>
    have h' : and2 (rowOK T a) (rowsOK T L) = true := hL
    rw [and2_iff] at h'
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact row_sound g h t h'.1
    · exact ih h'.2 r hr

/-- the packed tables that are computed from the rows are correct -/
theorem tbOf_ok (hn : (idx n).length = lanes n) (h : Small n l) : TbOk n l (tbOf n l) :=
  ⟨pkOf_ok hn h _ _ fun g _ => lev0_eq n g, pkOf_ok hn h _ _ fun g hg => lev1_eq n g hg, pkOf_ok hn h _ _ fun g hg => lev2_eq n g hg,
    levs_eq hn (v := fun _ _ => 1) l fun r _ => lev0_eq n _⟩

end Tammes.CertK

namespace Tammes
/-- the sum of two bounds -/
theorem TileBound.add {c0 : ℝ} {f0 f1 f2 h0 h1 h2 : ℤ × ℤ × ℤ × ℤ} {M M' : ℤ} (a : TileBound c0 f0 f1 f2 M) (b : TileBound c0 h0 h1 h2 M') :
    TileBound c0 (f0 + h0) (f1 + h1) (f2 + h2) (M + M') := fun R g0 g1 g2 t => by
  have x := a R g0 g1 g2 t
  have y := b R g0 g1 g2 t
  simp only [side, Prod.fst_add, Prod.snd_add] at x y ⊢
  push_cast
  rw [add_div]; linarith
theorem TileBound.cast {c0 : ℝ} {f0 f1 f2 h0 h1 h2 : ℤ × ℤ × ℤ × ℤ} {M M' : ℤ} (a : TileBound c0 f0 f1 f2 M) (e : (f0, f1, f2, M) = (h0, h1, h2, M')) :
    TileBound c0 h0 h1 h2 M' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e; exact a
end Tammes

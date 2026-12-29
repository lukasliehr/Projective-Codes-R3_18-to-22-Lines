import Lines.Main
import Lines.GeoAnti

/-! # Certificates at a smaller threshold

The search and the hull use a short number `c0`; the certificates of single triangulations may use a number `c1 ≤ c0` that is closer to the optimal value `c ≤ c1` (17 lines: this makes the trees of
boxes smaller). `unique_low`: the theorem of a case from its parts, with certificates at `c1`. -/

namespace Lines
open Tammes Hull27
open scoped RealInnerProductSpace

variable {n N : ℕ} {h : N = n + n} {c0 c1 c : ℝ}

theorem Seen.low (hc : c1 ≤ c0) {X : Fin n → V} {T : Atlas N} {R g : Fin N → Fin N → ℝ} {σ : Equiv.Perm (Fin N)} (S : Seen h c0 X T R g σ) : Seen h c1 X T R g σ :=
  { S with R_cos := fun x u e => hc.trans_lt (S.R_cos x u e) }

/-- a triangulation excluded at `c1` does not occur for coherence at most `c ≤ c1` -/
theorem SOutL.end_low {l : List (Triple N)} (k : SOutL h c1 l) (h1 : c1 ≤ c0) (hc : c ≤ c1) (G : (Fin n → V) → Prop) : SEndL h c0 c l G := fun X T R g σ s S q =>
  absurd q (k X T R g σ (s.mono hc) (S.low h1))
theorem SNearsL.low {E : List (Fin N × Fin N)} {M : List (Triple N)} {ps : List (Fin N → Fin N → ℝ)} {del : ℝ} (k : SNearsL h c1 c E M ps del) (h1 : c1 ≤ c0) : SNearsL h c0 c E M ps del :=
  fun X T R g σ s S q => k X T R g σ s (S.low h1) q

/-- **Uniqueness from the parts**, with certificates at the threshold `c1`. `ends`: the triangulations of the best configuration `X`, one of each type; `left`: the others that the search leaves. -/
theorem unique_low {P : Atlas N → Prop} {ends left : List (List (Triple N))} (h1 : c0 < 1) (h0 : 0 ≤ c) (hc : c ≤ c1) (hc1 : c1 ≤ c0) (none : SNoneL (n + 1) c0) (facts : SFactsL h c0 P)
    (search : SSearchL h c0 P (ends ++ left)) (out : ∀ l ∈ left, SOutL h c1 l) {X : Fin n → V} (fin : ∀ l ∈ ends, SEndL h c1 c l fun Y => CongruentL Y X) (Y : Fin n → V) (hY : SepL c Y) :
    CongruentL Y X := by
  have hc0 := hc.trans hc1
  refine OpenL.end (h := h) (c0 := c0) (P := P) (L := ends ++ left) (G := fun Y => CongruentL Y X)
    ⟨none, exists_hullA.hullL h (h0.trans hc0) h1, facts, search, fun l hl => ?_⟩ hc0 hY
  rcases List.mem_append.mp hl with m | m
  · exact fun Y T R g σ s S q => fin l m Y T R g σ s (S.low hc1) q
  · exact (out l m).end_low hc1 hc _
end Lines
#print axioms Lines.unique_low

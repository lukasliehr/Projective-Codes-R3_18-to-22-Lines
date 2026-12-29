import Lines.ForbidLZK
import Lines.ForbidL

/-! # Small forbidden maps: the sources of a local table -/

noncomputable section
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)}
theorem SrcK.nil {B : List (List ℕ)} : Src T τ (zipK [] B) := Src.nil
theorem SrcK.cons {Q n : ℕ} {ps : List ℕ} {A : List (ℕ × ℕ)} {B : List (List ℕ)} (h : Part T τ Q 0 n) (hs : Src T τ (zipK A B)) : Src T τ (zipK ((Q, n) :: A) (ps :: B)) := Src.cons h hs
end Lines.Forbid
end
#print axioms Lines.Forbid.SrcK.cons

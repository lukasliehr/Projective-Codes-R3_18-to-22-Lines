import Lines.ForbidPat
import Lines.GenPart

/-! # A small partial map inside a triangulation

`Embeds T τ p ψ`: the pattern `p` is a part of `T`, the label `a` is the vertex `ψ a`. `None T τ p`: `p` does not occur in `T`. Nothing here refers to a search. -/

noncomputable section
namespace Lines.Forbid
open Tammes Hull27 Hull27.Atlas Lines.Gen
variable {N : ℕ} {T : Atlas N} {τ : Equiv.Perm (Fin N)} {p : Pat} {ψ : ℕ → Fin N}

/-- the labels of the faces and their opposites -/
def Lab (p : Pat) (a : ℕ) : Prop := ∃ f ∈ p.faces, a = f.1 ∨ a = f.2.1 ∨ a = f.2.2 ∨ a = anti f.1 ∨ a = anti f.2.1 ∨ a = anti f.2.2

structure Embeds (T : Atlas N) (τ : Equiv.Perm (Fin N)) (p : Pat) (ψ : ℕ → Fin N) : Prop where
  inj : ∀ a b, Lab p a → Lab p b → ψ a = ψ b → a = b
  anti : ∀ a, Lab p a → ψ (anti a) = τ (ψ a)
  face : ∀ f ∈ p.faces, T.Tri (ψ f.1) (ψ f.2.1) (ψ f.2.2)
  deg : ∀ q ∈ p.degs, (T.nbr (ψ q.1)).card = q.2

/-- **The pattern does not occur in `T`.** -/
def None (T : Atlas N) (τ : Equiv.Perm (Fin N)) (p : Pat) : Prop := ∀ ψ, ¬ Embeds T τ p ψ

end Lines.Forbid
end

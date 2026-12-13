import Mathlib

namespace MHA
namespace LTL

/-! ## Syntax -/

/-- Formulas of linear temporal logic (Section 3.4). The only atomic formulas are `Q_σ`, and
both temporal operators are strict. -/
inductive Formula (α : Type*) where
  /-- `Q_σ`: the current position holds the letter `σ`. -/
  | letter (σ : α)
  /-- `φ ∧ ψ`. -/
  | and (φ ψ : Formula α)
  /-- `φ ∨ ψ`. -/
  | or (φ ψ : Formula α)
  /-- `¬φ`. -/
  | not (φ : Formula α)
  /-- `φ since ψ`: `ψ` held at some earlier position, and `φ` has held at every position
  strictly between that one and the current one. -/
  | since (φ ψ : Formula α)
  /-- `φ until ψ`: `ψ` holds at some later position, and `φ` holds at every position
  strictly between the current one and that one. -/
  | until (φ ψ : Formula α)

/-! ## Semantics -/

namespace Formula

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- The truth value of `w, i ⊨ φ`. For a fixed formula, `φ.eval w` is a Boolean vector
over the positions of `w`, just like the vectors of a B-RASP program. -/
def eval (w : Fin n → α) : Formula α → Fin n → Bool
  | .letter σ => fun i => decide (w i = σ)
  | .and φ ψ => fun i => φ.eval w i && ψ.eval w i
  | .or φ ψ => fun i => φ.eval w i || ψ.eval w i
  | .not φ => fun i => !(φ.eval w i)
  | .since φ ψ => fun i =>
      decide (∃ j, j < i ∧ ψ.eval w j = true ∧ ∀ k, j < k → k < i → φ.eval w k = true)
  | .until φ ψ => fun i =>
      decide (∃ j, i < j ∧ ψ.eval w j = true ∧ ∀ k, i < k → k < j → φ.eval w k = true)

variable (φ : Formula α)

/-- `w ∈ L(φ)` iff `w` is nonempty and `w, n ⊨ φ` at the last position. -/
def accepts (w : List α) : Prop :=
  ∃ h : 0 < w.length, φ.eval w.get ⟨w.length - 1, by omega⟩ = true

/-- The language `L(φ)` defined by `φ`. Every string in it is nonempty. -/
def language : Set (List α) := {w | φ.accepts w}

/-- `φ` defines `L`. -/
def Defines (L : Set (List α)) : Prop := φ.language = L

end Formula

/-- `L` is defined by some LTL formula. -/
def Definable {α : Type*} [DecidableEq α] (L : Set (List α)) : Prop :=
  ∃ φ : Formula α, φ.Defines L

end LTL
end MHA

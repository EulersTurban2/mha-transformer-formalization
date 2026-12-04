import Mathlib

namespace LTL

/- α is the used alphabet -/

inductive Formula (α : Type) [FinEnum α] where
  | f
  | t
  | q (σ : α)
  | conj (φ₁ : Formula α) (φ₂ : Formula α)
  | disj (φ₁ : Formula α) (φ₂ : Formula α)
  | neg (φ : Formula α)
  | sinc (φ₁ : Formula α) (φ₂ : Formula α)
  | unt (φ₁ : Formula α) (φ₂ : Formula α)

-- We might need to change the enumeration to start from 1. Currently it starts
-- from 0.
def Sat {α : Type} [FinEnum α] (w : List α) (i : Nat) (φ : Formula α) : Prop :=
  match φ with
  | .f => False
  | .t => True
  | .q σ => w[i]? = σ
  | .conj φ₁ φ₂ => Sat w i φ₁ ∧ Sat w i φ₂
  | .disj φ₁ φ₂ => Sat w i φ₁ ∨ Sat w i φ₂
  | .neg φ => ¬ Sat w i φ
  | .sinc φ₁ φ₂ => ∃ j, j < i ∧ Sat w j φ₂ ∧ (∀ k, j < k ∧ k < i → Sat w k φ₁)
  | .unt φ₁ φ₂ => ∃ j, i < j ∧ j < w.length ∧ Sat w j φ₂ ∧ (∀ k, i < k ∧ k < j → Sat w k φ₁)

def Acc {α : Type} [FinEnum α] (w : List α) (φ : Formula α) : Prop :=
  Sat w (w.length - 1) φ

def Lang {α : Type} [FinEnum α] (φ : Formula α) : Language α :=
  {w | w ≠ [] ∧ Acc w φ}

end LTL

import Mathlib

namespace MHA

variable {α : Type*}

/-- Concatenation of languages: `L₁ L₂ = { uv | u ∈ L₁, v ∈ L₂ }`. -/
def concat (L₁ L₂ : Set (List α)) : Set (List α) :=
  {w | ∃ u ∈ L₁, ∃ v ∈ L₂, w = u ++ v}

/-- The star-free regular languages (Section 2.1): the closure of `∅`, `{ε}` and `{σ}`
for each `σ ∈ Σ` under union, concatenation and complementation.

These are languages over `Σ*`. The languages recognized by transformers, B-RASP and LTL
never contain `ε`, so the comparison will be stated as "`L` is star-free and `ε ∉ L`". -/
inductive IsStarFree : Set (List α) → Prop
  /-- `∅` is star-free. -/
  | empty : IsStarFree ∅
  /-- `{ε}` is star-free. -/
  | epsilon : IsStarFree {[]}
  /-- `{σ}` is star-free, for each letter `σ`. -/
  | letter (σ : α) : IsStarFree {[σ]}
  /-- Star-free languages are closed under union. -/
  | union {L₁ L₂ : Set (List α)} : IsStarFree L₁ → IsStarFree L₂ → IsStarFree (L₁ ∪ L₂)
  /-- Star-free languages are closed under concatenation. -/
  | concat {L₁ L₂ : Set (List α)} :
      IsStarFree L₁ → IsStarFree L₂ → IsStarFree (MHA.concat L₁ L₂)
  /-- Star-free languages are closed under complementation (with respect to `Σ*`). -/
  | compl {L : Set (List α)} : IsStarFree L → IsStarFree Lᶜ

end MHA

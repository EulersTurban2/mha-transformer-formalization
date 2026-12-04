import Mathlib

namespace MHA
namespace BRASP

/-! ## Boolean formulas -/

/-- Boolean formulas over atoms of type `ι`: a Boolean combination of zero or more atoms. -/
inductive BExpr (ι : Type*) where
  /-- An atomic formula. -/
  | var (x : ι)
  /-- The constant `1`. -/
  | tt
  /-- The constant `0`. -/
  | ff
  /-- `¬e`. -/
  | not (e : BExpr ι)
  /-- `e₁ ∧ e₂`. -/
  | and (e₁ e₂ : BExpr ι)
  /-- `e₁ ∨ e₂`. -/
  | or (e₁ e₂ : BExpr ι)

/-- Evaluate a formula, given the truth value `ν x` of each atom `x`. -/
def BExpr.eval {ι : Type*} (ν : ι → Bool) : BExpr ι → Bool
  | .var x => ν x
  | .tt => true
  | .ff => false
  | .not e => !(e.eval ν)
  | .and e₁ e₂ => e₁.eval ν && e₂.eval ν
  | .or e₁ e₂ => e₁.eval ν || e₂.eval ν

/-! ## Atoms -/

/-- A reference to a Boolean vector: an initial vector `Q_σ`, or the vector computed by
operation number `k`. -/
inductive Ref (α : Type*) where
  /-- The initial vector `Q_σ`, where `Q_σ(i) = 1` iff `w_i = σ`. -/
  | letter (σ : α)
  /-- The vector computed by operation number `k` (counting from `0`). -/
  | vec (k : ℕ)

/-- In a binary predicate such as `S(i, j)`, which position an atom is evaluated at. -/
inductive Side where
  /-- The query position `i`. -/
  | query
  /-- The key/value position `j`. -/
  | key
  deriving DecidableEq, Repr

/-! ## Masks and attention direction -/

/-- The mask predicate `M(i, j)` of an attention operation. -/
inductive Mask where
  /-- `M(i, j) = 1`. -/
  | noMask
  /-- `M(i, j) = (j < i)`. -/
  | strictFuture
  /-- `M(i, j) = (j > i)`. -/
  | strictPast
  deriving DecidableEq, Repr

/-- `M(i, j)`. -/
def Mask.allows (M : Mask) {n : ℕ} (i j : Fin n) : Bool :=
  match M with
  | .noMask => true
  | .strictFuture => decide (j < i)
  | .strictPast => decide (i < j)

/-- Which position an attention operation picks among the candidates. -/
inductive Direction where
  /-- `◀`: the minimum `j`. -/
  | leftmost
  /-- `▶`: the maximum `j`. -/
  | rightmost
  deriving DecidableEq, Repr

/-- The leftmost or rightmost element of `s`, or `none` if `s` is empty. -/
def Direction.pick (dir : Direction) {n : ℕ} (s : Finset (Fin n)) : Option (Fin n) :=
  if h : s.Nonempty then
    some (match dir with
      | .leftmost => s.min' h
      | .rightmost => s.max' h)
  else none

/-! ## Operations and programs -/

/-- One B-RASP operation, which computes a new Boolean vector `P(i)`. -/
inductive Op (α : Type*) where
  /-- Position-wise operation `P(i) := R(i)`, where `R` is a Boolean combination of the
  vectors at position `i`. -/
  | pointwise (R : BExpr (Ref α))
  /-- Attention operation `P(i) := ◀_j [M(i, j), S(i, j)] V(i, j) : D(i)` (or `▶_j`).
  Let `j_i` be the leftmost (`◀`) or rightmost (`▶`) `j` with `M(i, j) ∧ S(i, j)`.
  Then `P(i) = V(i, j_i)` if `j_i` exists, and `P(i) = D(i)` otherwise. -/
  | attend (dir : Direction) (M : Mask) (S V : BExpr (Side × Ref α)) (D : BExpr (Ref α))

/-- A B-RASP program: a list of operations, run in order, and a designated output vector `Y`. -/
structure Program (α : Type*) where
  /-- The operations; operation number `k` computes `Ref.vec k`. -/
  ops : List (Op α)
  /-- The output vector `Y`. -/
  output : Ref α

/-! ## Semantics -/

variable {α : Type*} {n : ℕ}

/-- The truth values of the atoms of a binary formula at query position `i` and key
position `j`, where `val r` is the vector that reference `r` denotes. -/
def binVal (val : Ref α → Fin n → Bool) (i j : Fin n) : Side × Ref α → Bool
  | (.query, r) => val r i
  | (.key, r) => val r j

variable [DecidableEq α]

/-- The Boolean vector that reference `r` denotes, on input `w`, when the vectors computed
so far are `vecs`. A vector not computed yet reads as all-`false`. -/
def Ref.eval (w : Fin n → α) (vecs : List (Fin n → Bool)) : Ref α → Fin n → Bool
  | .letter σ => fun i => decide (w i = σ)
  | .vec k => vecs.getD k (fun _ => false)

/-- The Boolean vector computed by an operation, on input `w`, when the vectors computed
so far are `vecs`. -/
def Op.eval (w : Fin n → α) (vecs : List (Fin n → Bool)) : Op α → Fin n → Bool
  | .pointwise R => fun i => R.eval fun r => Ref.eval w vecs r i
  | .attend dir M S V D => fun i =>
      let val : Ref α → Fin n → Bool := Ref.eval w vecs
      let cand : Finset (Fin n) :=
        Finset.univ.filter fun j => M.allows i j && S.eval (binVal val i j)
      match dir.pick cand with
      | some j => V.eval (binVal val i j)
      | none => D.eval fun r => val r i

namespace Program

variable (P : Program α)

/-- The Boolean vectors computed by `P` on input `w`, in order. -/
def vectors (w : Fin n → α) : List (Fin n → Bool) :=
  P.ops.foldl (fun (vecs : List (Fin n → Bool)) (op : Op α) => vecs ++ [op.eval w vecs]) []

/-- The output vector `Y` of `P` on input `w`. -/
def outputVec (w : Fin n → α) : Fin n → Bool :=
  Ref.eval w (P.vectors w) P.output

/-- `P` accepts `w` iff `w` is nonempty and `Y(n) = 1` at the last position. -/
def accepts (w : List α) : Prop :=
  ∃ h : 0 < w.length, P.outputVec w.get ⟨w.length - 1, by omega⟩ = true

/-- The language recognized by `P`. Every string in it is nonempty. -/
def language : Set (List α) := {w | P.accepts w}

/-- `P` recognizes `L`. -/
def Recognizes (L : Set (List α)) : Prop := P.language = L

end Program

end BRASP
end MHA

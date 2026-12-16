import Mathlib

namespace BRASP

/- α is the used alphabet -/

inductive MType
  | none | past | future
  deriving DecidableEq, Repr
def MType.eval : MType → Nat → Nat → Bool
  | .none => fun _ _ => true
  | .past => fun i j => j < i
  | .future => fun i j => i < j

def SType := List Bool → List Bool → Bool
def VType := List Bool → List Bool → Bool
def DType := List Bool → Bool

inductive Command where
  | pos (E : List Bool → Bool)
  | min (M : MType) (S : SType) (V : VType) (D : DType)
  | max (M : MType) (S : SType) (V : VType) (D : DType)

/- The first program command is the rightmost element of the list. -/
def Program := List Command

def Q {α : Type} [FinEnum α] (w : List α) (σ : α) : Vector Bool w.length :=
  w.toArray.toVector.map (fun σ' => σ' == σ)

def column {n : Nat} (C : List (Vector Bool n)) (i : Fin n) : List Bool :=
  C.map (fun v => v[i])

/- A helper function for the position-wise operator. -/
def posOp {n : Nat} (E : List Bool → Bool) (C : List (Vector Bool n))
    (i : Fin n) : Bool := E (column C i)

/- A helper function for the minimization attention operator. -/
def minAttOp {n : Nat} (M : MType) (S : SType) (V : VType) (D : DType)
    (C : List (Vector Bool n)) (i : Fin n) : Bool :=
  let m := (Finset.univ.filter
    (fun j : Fin n => M.eval i j ∧ S (column C i) (column C j))
  ).min
  match m with
  | ⊤ => D (column C i)
  | (j : Fin n) => V (column C i) (column C j)

/- A helper function for the maximization attention operator. -/
def maxAttOp {n : Nat} (M : MType) (S : SType) (V : VType) (D : DType)
    (C : List (Vector Bool n)) (i : Fin n) : Bool :=
  let m := (Finset.univ.filter
    (fun j : Fin n => M.eval i j ∧ S (column C i) (column C j))
  ).max
  match m with
  | ⊥ => D (column C i)
  | (j : Fin n) => V (column C i) (column C j)

/- Execute a B-RASP program P on input w.
First element of the resulting list is the last generated boolean vector. -/
def Exec {α : Type} [FinEnum α] (w : List α) (P : Program)
    : List (Vector Bool w.length) :=
  match P with
  | [] => (FinEnum.toList α).map (Q w)
  | cmd :: P' =>
    let q := Exec w P'
    match cmd with
    | .pos E => Vector.ofFn (posOp E q) :: q
    | .min M S V D => Vector.ofFn (minAttOp M S V D q) :: q
    | .max M S V D => Vector.ofFn (maxAttOp M S V D q) :: q

/- We fix the last element of the last generated vector as the dedicated
acceptance bit. -/
def Acc {α : Type} [FinEnum α] (w : List α) (P : Program) : Bool :=
  match (Exec w P).head? with
  | none => false
  | some v => v.back? == true

def Lang {α : Type} [FinEnum α] (P : Program) : Language α :=
  {w | w ≠ [] ∧ Acc w P}

end  BRASP

import Mathlib

noncomputable section

namespace MHA

/-- Activation vectors `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-! ## Masks -/

/-- A mask is a relation `M(i, j)` on the positions of a length-`n` sequence, for every `n`,
together with a way to decide it. The decidability is stored *in* the structure, so that
`Finset.filter` works for an arbitrary mask. -/
structure Mask where
  /-- `allows i j` is `M(i, j)`: query position `i` may attend to key position `j`. -/
  allows : ∀ {n : ℕ}, Fin n → Fin n → Prop
  /-- `M(i, j)` is decidable. -/
  decAllows : ∀ {n : ℕ} (i j : Fin n), Decidable (allows i j)

attribute [instance] Mask.decAllows

namespace Mask

/-- No masking: `M(i, j) = 1`. -/
def noMask : Mask where
  allows _ _ := True
  decAllows _ _ := inferInstanceAs (Decidable True)

/-- Strict future masking: `M(i, j) = (j < i)`. -/
def strictFuture : Mask where
  allows i j := j < i
  decAllows i j := inferInstanceAs (Decidable (j < i))

/-- Strict past masking: `M(i, j) = (j > i)`. -/
def strictPast : Mask where
  allows i j := i < j
  decAllows i j := inferInstanceAs (Decidable (i < j))

/-- Non-strict future masking (causal / decoder masking): `M(i, j) = (j ≤ i)`. -/
def future : Mask where
  allows i j := j ≤ i
  decAllows i j := inferInstanceAs (Decidable (j ≤ i))

/-- Non-strict past masking: `M(i, j) = (j ≥ i)`. -/
def past : Mask where
  allows i j := i ≤ j
  decAllows i j := inferInstanceAs (Decidable (i ≤ j))

end Mask

/-! ## Attention weighting rules -/

/-- Tie-breaking for unique-hard attention: pick one element of a nonempty set of positions. -/
inductive TieBreak where
  /-- `C(I) = min I`. -/
  | leftmost
  /-- `C(I) = max I`. -/
  | rightmost
  deriving DecidableEq, Repr

/-- Apply a tie-breaking rule to a nonempty set of positions. -/
def TieBreak.choose (C : TieBreak) {n : ℕ} (s : Finset (Fin n)) (h : s.Nonempty) : Fin n :=
  match C with
  | .leftmost => s.min' h
  | .rightmost => s.max' h

structure Weighting where
  /-- `weights U s j`: the weight on position `j`, given unmasked positions `U` and scores `s`. -/
  weights : ∀ {n : ℕ}, Finset (Fin n) → (Fin n → ℝ) → Fin n → ℝ

namespace Weighting

/-- `argmaxSet U s = { j ∈ U | ∀ j' ∈ U, s j' ≤ s j }`: the best-scoring unmasked positions
(`B_i` in the paper). -/
def argmaxSet {n : ℕ} (U : Finset (Fin n)) (s : Fin n → ℝ) : Finset (Fin n) :=
  U.filter fun j => ∀ j' ∈ U, s j' ≤ s j

/-- The position selected by unique-hard attention (`j_i = C(B_i)` in the paper), or `none`.

Branching on `B ≠ ∅` instead of `U ≠ ∅` avoids a proof obligation inside the definition.
The two are equivalent (a finite nonempty set of reals has a maximum). This is a lemma to
prove. -/
def select (C : TieBreak) {n : ℕ} (U : Finset (Fin n)) (s : Fin n → ℝ) : Option (Fin n) :=
  if h : (argmaxSet U s).Nonempty then some (C.choose (argmaxSet U s) h) else none

/-- Softmax attention: `w_j = exp(s_j) / Σ_{k ∈ U} exp(s_k)` for `j ∈ U`, and `0` otherwise. -/
def softmax : Weighting where
  weights U s j := if j ∈ U then Real.exp (s j) / ∑ k ∈ U, Real.exp (s k) else 0

/-- Unique-hard attention: all the weight goes to the single selected position. -/
def uniqueHard (C : TieBreak) : Weighting where
  weights U s j := if select C U s = some j then 1 else 0

/-- Average-hard attention: the weight is spread uniformly over all best-scoring positions. -/
def averageHard : Weighting where
  weights U s j := if j ∈ argmaxSet U s then ((argmaxSet U s).card : ℝ)⁻¹ else 0

/-- The intended contract of a weighting rule: the weights form a probability distribution
on `U` (or are all zero when `U` is empty). -/
def IsNormalized (W : Weighting) : Prop :=
  ∀ (n : ℕ) (U : Finset (Fin n)) (s : Fin n → ℝ),
    (∀ j, 0 ≤ W.weights U s j) ∧
    (∀ j, j ∉ U → W.weights U s j = 0) ∧
    (U.Nonempty → ∑ j ∈ U, W.weights U s j = 1)

end Weighting

/-! ## Attention heads -/

/-- A single attention head. -/
structure AttentionHead (d : ℕ) where
  /-- Score function `f_S : ℝ^d × ℝ^d → ℝ`, bilinear. Arguments are (query, key). -/
  score : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ
  /-- Additive positional score bias `b_n(i, j)`. Default `0`. -/
  scoreBias : (n : ℕ) → Fin n → Fin n → ℝ := fun _ _ _ => 0
  /-- Mask `M`. -/
  mask : Mask
  /-- How scores become weights. -/
  weighting : Weighting
  /-- Value function `f_V : ℝ^d → ℝ^d`, linear. In multi-head attention this also absorbs
  the head's block of the output projection `W_O`. -/
  value : Vec d →ₗ[ℝ] Vec d

namespace AttentionHead

variable {d : ℕ} (A : AttentionHead d) {n : ℕ}

/-- `U_i = { j | M(i, j) }`: the unmasked positions for query `i`. -/
def unmasked (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => A.mask.allows i j

/-- The scores of query `i` against every key `j`: `f_S(x_i, x_j) + b_n(i, j)`. -/
def scores (x : Fin n → Vec d) (i : Fin n) : Fin n → ℝ :=
  fun j => A.score (x i) (x j) + A.scoreBias n i j

/-- The attention weights of query `i`. -/
def weights (x : Fin n → Vec d) (i : Fin n) : Fin n → ℝ :=
  A.weighting.weights (A.unmasked i) (A.scores x i)

/-- The head's output at position `i`: `Σ_j w_{ij} • f_V(x_j)`. -/
def apply (x : Fin n → Vec d) (i : Fin n) : Vec d :=
  ∑ j, A.weights x i j • A.value (x j)

end AttentionHead

/-! ## Position-wise components -/

/-- `ReLU(z) = max(z, 0)`. -/
def relu (z : ℝ) : ℝ := max z 0

/-- Layer normalization with gain `γ`, bias `β` and stabilizer `ε`:
`LN(x)_k = γ_k · (x_k - μ) / √(var + ε) + β_k`. -/
def layerNorm {d : ℕ} (γ β : Vec d) (ε : ℝ) (x : Vec d) : Vec d :=
  let μ : ℝ := (∑ k, x k) / d
  let var : ℝ := (∑ k, (x k - μ) ^ 2) / d
  fun k => γ k * (x k - μ) / Real.sqrt (var + ε) + β k

/-- The weights of a two-layer feed-forward network `x ↦ W₂ · σ(W₁ · x + b₁) + b₂`.
The activation `σ` is a field of `Layer`, not of `FFN`. -/
structure FFN (d : ℕ) where
  /-- Hidden width. -/
  hidden : ℕ
  /-- First linear map `ℝ^d → ℝ^hidden`. -/
  W₁ : Vec d →ₗ[ℝ] Vec hidden
  /-- First bias. -/
  b₁ : Vec hidden
  /-- Second linear map `ℝ^hidden → ℝ^d`. -/
  W₂ : Vec hidden →ₗ[ℝ] Vec d
  /-- Second bias. -/
  b₂ : Vec d

/-- Evaluate the FFN with activation `σ` on a single vector. -/
def FFN.apply {d : ℕ} (f : FFN d) (σ : ℝ → ℝ) (x : Vec d) : Vec d :=
  f.W₂ (fun k => σ ((f.W₁ x) k + f.b₁ k)) + f.b₂

/-! ## Transformer layer -/

structure Layer (d : ℕ) where
  /-- The attention heads. Their outputs are summed. -/
  heads : List (AttentionHead d)
  /-- The feed-forward sublayer. -/
  ffn : FFN d
  /-- FFN activation. Default ReLU. -/
  act : ℝ → ℝ := relu
  /-- Normalization applied before attention. -/
  attnPreNorm : Vec d → Vec d := id
  /-- Normalization applied after the attention residual. -/
  attnPostNorm : Vec d → Vec d := id
  /-- Normalization applied before the FFN. -/
  ffnPreNorm : Vec d → Vec d := id
  /-- Normalization applied after the FFN residual. -/
  ffnPostNorm : Vec d → Vec d := id

namespace Layer

variable {d : ℕ} (L : Layer d) {n : ℕ}

/-- Multi-head attention: the sum of the heads' outputs at position `i`. -/
def attention (x : Fin n → Vec d) (i : Fin n) : Vec d :=
  (L.heads.map fun A => A.apply x i).sum

def apply (x : Fin n → Vec d) : Fin n → Vec d :=
  let c : Fin n → Vec d := fun i =>
    L.attnPostNorm (L.attention (fun j => L.attnPreNorm (x j)) i + x i)
  fun i => L.ffnPostNorm (L.ffn.apply L.act (L.ffnPreNorm (c i)) + c i)

end Layer

/-! ## Transformer -/

structure Transformer (α : Type*) (d : ℕ) where
  /-- Word embedding `emb : Σ → ℝ^d`. -/
  emb : α → Vec d
  /-- Position embedding family `θ_n : [n] → ℝ^d`. Default `0` (no position embedding). -/
  pos : (n : ℕ) → Fin n → Vec d := fun _ _ => 0
  /-- The layers, in the order they are applied: the head of the list is `layer_1`. -/
  layers : List (Layer d)
  /-- Final normalization (pre-LN transformers apply one LN at the end). Default `id`. -/
  finalNorm : Vec d → Vec d := id
  /-- Output layer, linear part `ℝ^d → ℝ`. -/
  outWeight : Vec d →ₗ[ℝ] ℝ
  /-- Output layer, bias. -/
  outBias : ℝ

namespace Transformer

variable {α : Type*} {d : ℕ} (T : Transformer α d)

/-- Number of layers. -/
def depth : ℕ := T.layers.length

/-- Input embedding at position `i`: `emb(w_i) + θ_n(i)`. -/
def embed {n : ℕ} (w : Fin n → α) : Fin n → Vec d :=
  fun i => T.emb (w i) + T.pos n i

/-- `T(w)`. Its value at position `i` is `[T(w)]_i`. -/
def eval {n : ℕ} (w : Fin n → α) : Fin n → Vec d :=
  fun i => T.finalNorm
    (T.layers.foldl (fun (x : Fin n → Vec d) (L : Layer d) => L.apply x) (T.embed w) i)

/-- The output layer, an affine map `ℝ^d → ℝ`. -/
def out (v : Vec d) : ℝ := T.outWeight v + T.outBias

/-- `T` accepts `w` iff `w` is nonempty and the output is nonnegative at the last position. -/
def accepts (w : List α) : Prop :=
  ∃ h : 0 < w.length, 0 ≤ T.out (T.eval w.get ⟨w.length - 1, by omega⟩)

/-- The language recognized by `T`. Every string in it is nonempty. -/
def language : Set (List α) := {w | T.accepts w}

/-- `T` recognizes `L`. -/
def Recognizes (L : Set (List α)) : Prop := T.language = L

end Transformer

end MHA

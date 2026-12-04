import MHA.Transformer

noncomputable section

namespace MHA
namespace MaskedHard

/-! ## Masks -/

/-- The masks allowed in Section 4.1: no masking, or strict masking in either direction. -/
inductive MaskKind where
  /-- `M(i, j) = 1`. -/
  | noMask
  /-- `M(i, j) = (j < i)`. -/
  | strictFuture
  /-- `M(i, j) = (j > i)`. -/
  | strictPast
  deriving DecidableEq, Repr

namespace MaskKind

/-- The general mask corresponding to a mask kind. -/
def toMask : MaskKind → Mask
  | .noMask => Mask.noMask
  | .strictFuture => Mask.strictFuture
  | .strictPast => Mask.strictPast

variable {n : ℕ} (i j : Fin n)

@[simp] theorem allows_noMask : (toMask .noMask).allows i j ↔ True := Iff.rfl

@[simp] theorem allows_strictFuture : (toMask .strictFuture).allows i j ↔ j < i := Iff.rfl

@[simp] theorem allows_strictPast : (toMask .strictPast).allows i j ↔ i < j := Iff.rfl

end MaskKind

/-! ## Instances of the general structures -/

variable {α : Type*} {d : ℕ}

/-- A masked hard-attention head: unique-hard attention with tie-breaking `C`, one of the
masks of Section 4.1, and no score bias. -/
def head (score : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ) (m : MaskKind) (C : TieBreak)
    (value : Vec d →ₗ[ℝ] Vec d) : AttentionHead d where
  score := score
  mask := m.toMask
  weighting := Weighting.uniqueHard C
  value := value

/-- A masked hard-attention layer: one head and a ReLU FFN, with no normalization.
(`act` and the norms keep their defaults `relu` and `id`.) -/
def layer (A : AttentionHead d) (ffn : FFN d) : Layer d where
  heads := [A]
  ffn := ffn

/-- A masked hard-attention transformer: no position embedding and no final normalization.
(`pos` and `finalNorm` keep their defaults `0` and `id`.) -/
def transformer (emb : α → Vec d) (layers : List (Layer d)) (outWeight : Vec d →ₗ[ℝ] ℝ)
    (outBias : ℝ) : Transformer α d where
  emb := emb
  layers := layers
  outWeight := outWeight
  outBias := outBias

/-! ## The class of masked hard-attention transformers -/

/-- `A` is a masked hard-attention head. -/
def IsHead (A : AttentionHead d) : Prop :=
  ∃ (score : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ) (m : MaskKind) (C : TieBreak)
    (value : Vec d →ₗ[ℝ] Vec d), A = head score m C value

/-- `L` is a masked hard-attention layer. -/
def IsLayer (L : Layer d) : Prop :=
  ∃ (A : AttentionHead d) (ffn : FFN d), IsHead A ∧ L = layer A ffn

/-- `T` is a masked hard-attention transformer. -/
def IsTransformer (T : Transformer α d) : Prop :=
  ∃ (emb : α → Vec d) (layers : List (Layer d)) (outWeight : Vec d →ₗ[ℝ] ℝ) (outBias : ℝ),
    (∀ L ∈ layers, IsLayer L) ∧ T = transformer emb layers outWeight outBias

/-- `L` is recognized by some masked hard-attention transformer. -/
def Recognizable (L : Set (List α)) : Prop :=
  ∃ (d : ℕ) (T : Transformer α d), IsTransformer T ∧ T.Recognizes L

/-! ## Computation rules for the instance -/

/-- On a masked hard-attention head, the general `Σ_j w_{ij} • f_V(x_j)` is the paper's
`f_V(x_{j_i})`, where `j_i = C(B_i)`, or `0` if there is no such position. -/
theorem head_apply (score : Vec d →ₗ[ℝ] Vec d →ₗ[ℝ] ℝ) (m : MaskKind) (C : TieBreak)
    (value : Vec d →ₗ[ℝ] Vec d) {n : ℕ} (x : Fin n → Vec d) (i : Fin n) :
    (head score m C value).apply x i =
      match Weighting.select C (Finset.univ.filter fun j => m.toMask.allows i j)
          (fun j => score (x i) (x j)) with
      | some j => value (x j)
      | none => 0 := by
  sorry

/-- On a masked hard-attention layer, the general layer map is equation (1):
`c = att(x) + x`, `y_i = ffn(c_i) + c_i`. -/
theorem layer_apply (A : AttentionHead d) (ffn : FFN d) {n : ℕ} (x : Fin n → Vec d) :
    (layer A ffn).apply x =
      let c : Fin n → Vec d := fun i => A.apply x i + x i
      fun i => ffn.apply relu (c i) + c i := by
  sorry

/-- On a masked hard-attention transformer, evaluation is
`layer_k(⋯ layer_1(emb(w)) ⋯)`, with no position embedding or final normalization. -/
theorem transformer_eval (emb : α → Vec d) (layers : List (Layer d))
    (outWeight : Vec d →ₗ[ℝ] ℝ) (outBias : ℝ) {n : ℕ} (w : Fin n → α) :
    (transformer emb layers outWeight outBias).eval w =
      layers.foldl (fun (x : Fin n → Vec d) (L : Layer d) => L.apply x) (fun i => emb (w i)) := by
  sorry

end MaskedHard
end MHA

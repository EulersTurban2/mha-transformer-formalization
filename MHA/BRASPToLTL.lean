import MHA.LTL
import MHA.BRASP

theorem brasp_expressible_in_ltl {α : Type} [FinEnum α]
    : ∀ P : BRASP.Program, ∃ φ : LTL.Formula α, BRASP.Lang P = LTL.Lang φ := sorry

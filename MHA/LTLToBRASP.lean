import MHA.LTL
import MHA.BRASP

theorem ltl_expressible_in_brasp {α : Type} [FinEnum α]
    : ∀ φ : LTL.Formula α, ∃ P : BRASP.Program, LTL.Lang φ = BRASP.Lang P := sorry

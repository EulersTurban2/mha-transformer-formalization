import MHA.StarFree
import MHA.LTL
import MHA.SplitEquiv

namespace MHA

/-! ## Concatenation and the empty word -/

/-- Removing `ε` from a concatenation: either both factors are nonempty, or one factor is
`ε` and the other factor is the whole (nonempty) word. -/
theorem concat_diff_nil {α : Type*} (L₁ L₂ : Set (List α)) :
    concat L₁ L₂ \ {[]} =
      concat (L₁ \ {[]}) (L₂ \ {[]}) ∪
        ({w | [] ∈ L₂ ∧ w ∈ L₁ \ {[]}} ∪ {w | [] ∈ L₁ ∧ w ∈ L₂ \ {[]}}) := by
  ext w
  simp only [concat, Set.mem_diff, Set.mem_union, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨u, hu, v, hv, rfl⟩, hne⟩
    by_cases hu0 : u = []
    · subst hu0
      exact Or.inr (Or.inr ⟨hu, hv, hne⟩)
    · by_cases hv0 : v = []
      · subst hv0
        refine Or.inr (Or.inl ⟨hv, ?_, hne⟩)
        rw [List.append_nil]
        exact hu
      · exact Or.inl ⟨u, ⟨hu, hu0⟩, v, ⟨hv, hv0⟩, rfl⟩
  · rintro (⟨u, ⟨hu, hu0⟩, v, ⟨hv, -⟩, rfl⟩ | ⟨hε, hw, hw0⟩ | ⟨hε, hw, hw0⟩)
    · exact ⟨⟨u, hu, v, hv, rfl⟩, by simp [hu0]⟩
    · exact ⟨⟨w, hw, [], hε, by simp⟩, hw0⟩
    · exact ⟨⟨[], hε, w, hw, by simp⟩, hw0⟩

namespace LTL
namespace Formula

variable {α : Type*}

/-! ## Derived formulas

The grammar has no constants, so `0` and `1` are written with some letter `σ`. -/

/-- `0`, written `Q_σ ∧ ¬Q_σ`. -/
def bot (σ : α) : Formula α := .and (.letter σ) (.not (.letter σ))

/-- `1`, written `¬0`. -/
def top (σ : α) : Formula α := .not (bot σ)

/-- "The current position is the first one", written `¬(0 since 1)`. -/
def atFirst (σ : α) : Formula α := .not (.since (bot σ) (top σ))

variable [DecidableEq α] {n : ℕ}

/-! ## Evaluation -/

@[simp] theorem eval_letter (σ : α) (w : Fin n → α) (i : Fin n) :
    (Formula.letter σ).eval w i = decide (w i = σ) := rfl

@[simp] theorem eval_and (φ ψ : Formula α) (w : Fin n → α) (i : Fin n) :
    (Formula.and φ ψ).eval w i = (φ.eval w i && ψ.eval w i) := rfl

@[simp] theorem eval_or (φ ψ : Formula α) (w : Fin n → α) (i : Fin n) :
    (Formula.or φ ψ).eval w i = (φ.eval w i || ψ.eval w i) := rfl

@[simp] theorem eval_not (φ : Formula α) (w : Fin n → α) (i : Fin n) :
    (Formula.not φ).eval w i = !(φ.eval w i) := rfl

theorem eval_since (φ ψ : Formula α) (w : Fin n → α) (i : Fin n) :
    (Formula.since φ ψ).eval w i =
      decide (∃ j, j < i ∧ ψ.eval w j = true ∧ ∀ k, j < k → k < i → φ.eval w k = true) :=
  rfl

@[simp] theorem eval_bot (σ : α) (w : Fin n → α) (i : Fin n) : (bot σ).eval w i = false := by
  simp [bot]

@[simp] theorem eval_top (σ : α) (w : Fin n → α) (i : Fin n) : (top σ).eval w i = true := by
  simp [top]

/-- `atFirst σ` holds exactly at position `0`. -/
theorem eval_atFirst (σ : α) (w : Fin n → α) (i : Fin n) :
    (atFirst σ).eval w i = decide (i.val = 0) := by
  -- `0 since 1` holds iff there is an earlier position `j` with nothing strictly between
  -- `j` and `i`, i.e. iff `i ≠ 0` (take `j = i - 1`).
  have key : (∃ j, j < i ∧ (top σ).eval w j = true ∧
      ∀ k, j < k → k < i → (bot σ).eval w k = true) ↔ ¬ i.val = 0 := by
    constructor
    · rintro ⟨j, hj, -, -⟩
      have : j.val < i.val := hj
      omega
    · intro hi
      refine ⟨⟨i.val - 1, by have := i.isLt; omega⟩, ?_, eval_top σ w _, ?_⟩
      · show i.val - 1 < i.val
        omega
      · intro k hk hki
        have h₁ : i.val - 1 < k.val := hk
        have h₂ : k.val < i.val := hki
        exfalso
        omega
  first
    | rw [atFirst, eval_not, eval_since, ← decide_not, decide_eq_decide, key, not_not]
    | (simp only [atFirst, eval_not, eval_since]; rw [key]; simp)

/-! ## Languages -/

@[simp] theorem nil_not_mem_language (φ : Formula α) : [] ∉ φ.language := by
  rintro ⟨h, -⟩
  exact Nat.lt_irrefl 0 h

/-- A nonempty word `a :: w` is in `L(φ)` iff `φ` holds at its last position `|w|`. -/
theorem cons_mem_language (φ : Formula α) (a : α) (w : List α) :
    a :: w ∈ φ.language ↔ φ.eval (a :: w).get (Fin.last w.length) = true :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨Nat.succ_pos _, h⟩⟩

@[simp] theorem language_bot (σ : α) : (bot σ).language = ∅ := by
  ext w
  rcases w with _ | ⟨a, w⟩
  · simp
  · simp [cons_mem_language]

theorem language_or (φ ψ : Formula α) :
    (Formula.or φ ψ).language = φ.language ∪ ψ.language := by
  ext w
  rcases w with _ | ⟨a, w⟩
  · simp
  · simp [cons_mem_language]

theorem language_not (φ : Formula α) :
    (Formula.not φ).language = φ.languageᶜ \ {[]} := by
  ext w
  rcases w with _ | ⟨a, w⟩
  · simp
  · simp [cons_mem_language]

/-! ## Star-free languages are LTL-definable -/

/-- **Hard part 1.** LTL-definable languages are closed under concatenation. -/
theorem exists_language_eq_concat [Fintype α] (φ₁ φ₂ : Formula α) :
    ∃ χ : Formula α, χ.language = concat φ₁.language φ₂.language := by
  sorry

/-- Every star-free language, with `ε` removed, is defined by an LTL formula. -/
theorem exists_language_eq_diff [Fintype α] [Nonempty α] {L : Set (List α)}
    (hL : IsStarFree L) : ∃ φ : Formula α, φ.language = L \ {[]} := by
  induction hL with
  | empty => exact ⟨bot (Classical.arbitrary α), by simp⟩
  | epsilon => exact ⟨bot (Classical.arbitrary α), by simp⟩
  | letter σ =>
    -- `{σ}` is "the last position holds `σ` and is the first position".
    refine ⟨.and (.letter σ) (atFirst σ), ?_⟩
    ext w
    rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp [cons_mem_language, eval_atFirst]
  | union _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, h₁⟩ := ih₁
    obtain ⟨φ₂, h₂⟩ := ih₂
    exact ⟨.or φ₁ φ₂, by rw [language_or, h₁, h₂, Set.union_diff_distrib]⟩
  | @concat L₁ L₂ _ _ ih₁ ih₂ =>
    obtain ⟨φ₁, h₁⟩ := ih₁
    obtain ⟨φ₂, h₂⟩ := ih₂
    obtain ⟨χ, hχ⟩ := exists_language_eq_concat φ₁ φ₂
    -- A split with `ε` on one side: it contributes `L \ {ε}` if `ε ∈ L'`, and nothing otherwise.
    have side : ∀ (L L' : Set (List α)) (φ : Formula α), φ.language = L \ {[]} →
        ∃ ψ : Formula α, ψ.language = {w | [] ∈ L' ∧ w ∈ L \ {[]}} := by
      intro L L' φ hφ
      by_cases hε : [] ∈ L'
      · exact ⟨φ, by rw [hφ]; ext w; simp [hε]⟩
      · exact ⟨bot (Classical.arbitrary α), by ext w; simp [hε]⟩
    obtain ⟨ψ₁, hψ₁⟩ := side L₁ L₂ φ₁ h₁
    obtain ⟨ψ₂, hψ₂⟩ := side L₂ L₁ φ₂ h₂
    refine ⟨.or χ (.or ψ₁ ψ₂), ?_⟩
    rw [language_or, language_or, hχ, h₁, h₂, hψ₁, hψ₂, concat_diff_nil]
  | compl _ ih =>
    obtain ⟨φ, h⟩ := ih
    refine ⟨.not φ, ?_⟩
    rw [language_not, h]
    ext w
    simp only [Set.mem_diff, Set.mem_compl_iff, Set.mem_singleton_iff]
    tauto

/-! ## LTL-definable languages are star-free -/

section

omit [DecidableEq α]

private theorem starFree_bounded_union {ι : Type*} {S : Set ι} (hS : S.Finite)
    (L : ι → Set (List α)) (hL : ∀ t ∈ S, IsStarFree (L t)) :
    IsStarFree (⋃ t ∈ S, L t) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => simpa using (IsStarFree.empty (α := α))
  | @insert t S _ _ ih =>
    simpa using (hL t (Set.mem_insert t S)).union
      (ih fun s hs => hL s (Set.mem_insert_of_mem _ hs))

/-- Each depth has finitely many classes. A class at the next depth tests the
presence or absence of each possible split into two classes and a letter. -/
private theorem finite_starFree_classes [Fintype α] (k : ℕ) :
    (Set.range (cls (α := α) k)).Finite ∧ ∀ w : List α, IsStarFree (cls k w) := by
  classical
  induction k with
  | zero =>
    exact ⟨Set.finite_range_const, fun _ => by
      simpa [cls] using (IsStarFree.empty (α := α)).compl⟩
  | succ k ih =>
    obtain ⟨hfin, hclass⟩ := ih
    let classes := Set.range (cls (α := α) k)
    let T := classes ×ˢ ((Set.univ : Set α) ×ˢ classes)
    have hT : T.Finite := hfin.prod (Set.finite_univ.prod hfin)
    have hsub (w : List α) : splitTypes (cls k) w ⊆ T := by
      rintro _ ⟨u, a, v, _, rfl⟩
      exact ⟨⟨u, rfl⟩, Set.mem_univ a, ⟨v, rfl⟩⟩
    constructor
    · apply (hT.powerset.image (fun S => {x | splitTypes (cls k) x = S})).subset
      rintro _ ⟨w, rfl⟩
      exact ⟨_, hsub w, rfl⟩
    · intro w
      let occurs := fun t => {x : List α | t ∈ splitTypes (cls k) x}
      have hocc t (ht : t ∈ T) : IsStarFree (occurs t) := by
        rcases t with ⟨C, a, D⟩
        obtain ⟨⟨u, rfl⟩, _, ⟨v, rfl⟩⟩ := ht
        convert (hclass u).concat ((IsStarFree.letter a).concat (hclass v)) using 1
        ext x
        -- Both memberships say that x splits into a prefix in C, the letter a, and a suffix in D.
        simp [occurs, splitTypes, concat, mem_cls_iff]
        grind only
      -- Exclude the words that disagree with w on at least one split.
      let bad := fun t => {x : List α | ¬(t ∈ splitTypes (cls k) x ↔ t ∈ splitTypes (cls k) w)}
      have hbad t (ht : t ∈ T) : IsStarFree (bad t) := by
        by_cases hw : t ∈ splitTypes (cls k) w
        · simpa [bad, occurs, hw, Set.compl_def] using (hocc t ht).compl
        · simpa [bad, occurs, hw] using hocc t ht
      convert (starFree_bounded_union hT bad hbad).compl using 1
      ext x
      simp only [mem_cls_succ, Set.ext_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists,
        bad, Set.mem_ofPred_eq, not_not]
      refine ⟨fun h t _ => h t, fun h t => ?_⟩
      by_cases ht : t ∈ T
      · exact h t ht
      · exact ⟨fun hx => (ht (hsub x hx)).elim, fun hw => (ht (hsub w hw)).elim⟩

private theorem split_append {x y u v : List α} {a : α} (h : x ++ y = u ++ a :: v) :
    (∃ r, x = u ++ a :: r ∧ v = r ++ y) ∨ (∃ l, y = l ++ a :: v ∧ u = x ++ l) := by
  rcases List.append_eq_append_iff.mp h with ⟨l, hu, hy⟩ | ⟨r, hx, hr⟩
  · exact Or.inr ⟨l, hy, hu⟩
  · rcases List.cons_eq_append_iff.mp hr with ⟨rfl, hy⟩ | ⟨s, rfl, hv⟩
    · exact Or.inr ⟨[], hy, by simpa using hx.symm⟩
    · exact Or.inl ⟨s, hx, hv⟩

private theorem cls_append {k : ℕ} {x x' y y' : List α}
    (hx : cls k x = cls k x') (hy : cls k y = cls k y') :
    cls k (x ++ y) = cls k (x' ++ y') := by
  induction k generalizing x x' y y' with
  | zero => rfl
  | succ k ih =>
    have matchSplit {x x' y y' : List α} (hx : cls (k + 1) x = cls (k + 1) x')
        (hy : cls (k + 1) y = cls (k + 1) y') (u a v) (h : x ++ y = u ++ a :: v) :
        ∃ u' v', x' ++ y' = u' ++ a :: v' ∧ cls k u = cls k u' ∧ cls k v = cls k v' := by
      rcases split_append h with ⟨r, hr, rfl⟩ | ⟨l, hl, rfl⟩
      · obtain ⟨u', r', he, hu, hr'⟩ := exists_split_of_cls_succ_eq hx hr
        exact ⟨u', r' ++ y', by simp [he], hu, ih hr' (cls_eq_of_cls_succ_eq hy)⟩
      · obtain ⟨l', v', he, hl', hv⟩ := exists_split_of_cls_succ_eq hy hl
        exact ⟨x' ++ l', v', by simp [he], ih (cls_eq_of_cls_succ_eq hx) hl', hv⟩
    apply cls_succ_eq_of_forall (matchSplit hx hy)
    intro u a v h
    obtain ⟨p, q, he, hp, hq⟩ := matchSplit hx.symm hy.symm u a v h
    exact ⟨p, q, he, hp.symm, hq.symm⟩

private theorem cls_cons {k : ℕ} (a : α) {v v' : List α} (h : cls k v = cls k v') :
    cls k (a :: v) = cls k (a :: v') :=
  cls_append (x := [a]) rfl h

private theorem split_at_index (w : List α) (i : ℕ) (hi : i < w.length) :
    ∃ u a v, w = u ++ a :: v ∧ u.length = i := by
  refine ⟨w.take i, w[i], w.drop (i + 1), ?_, by simp [Nat.min_eq_left (Nat.le_of_lt hi)]⟩
  rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- Choosing a position in a segment is equivalent to splitting it at a letter.
The prefix length gives the index relative to the start of the segment. -/
private theorem exists_in_segment (m : List α) (lo : ℕ) (bound : lo + m.length ≤ n)
    {R P : Fin n → Prop} {Q : List α → α → List α → Prop}
    (range_iff : ∀ i, R i ↔ lo ≤ i.val ∧ i.val < lo + m.length)
    (at_split : ∀ i p b q, m = p ++ b :: q → i.val = lo + p.length → (P i ↔ Q p b q)) :
    (∃ i, R i ∧ P i) ↔ ∃ p b q, m = p ++ b :: q ∧ Q p b q := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨hl, hr⟩ := (range_iff i).1 hi
    obtain ⟨p, b, q, hm, hp⟩ := split_at_index m (i.val - lo) (by omega)
    exact ⟨p, b, q, hm, (at_split i p b q hm (by omega)).1 h⟩
  · rintro ⟨p, b, q, hm, h⟩
    have hlt : lo + p.length < lo + m.length := by simp [hm]
    let i : Fin n := ⟨lo + p.length, hlt.trans_le bound⟩
    exact ⟨i, (range_iff i).2 ⟨Nat.le_add_right _ _, hlt⟩, (at_split i p b q hm rfl).2 h⟩

end

-- Evaluate the existing semantics at the displayed letter of u ++ a :: v.
private abbrev evalAtSplit (φ : Formula α) (u : List α) (a : α) (v : List α) : Bool :=
  φ.eval (u ++ a :: v).get ⟨u.length, by simp⟩

private theorem eval_eq_at_split (φ : Formula α) {w u v : List α} {a : α}
    (i : Fin w.length) (hw : w = u ++ a :: v) (hi : i.val = u.length) :
    φ.eval w.get i = evalAtSplit φ u a v := by
  subst w
  exact congrArg (φ.eval (u ++ a :: v).get) (Fin.ext hi)

/-- The positions strictly between two displayed letters are the splits of `m`. -/
private theorem between_at_split (φ : Formula α) {w p m q : List α} {a b : α}
    (i j : Fin w.length) (hw : w = p ++ a :: (m ++ b :: q))
    (hi : i.val = p.length) (hj : j.val = (p ++ a :: m).length) :
    (∀ k, i < k → k < j → φ.eval w.get k = true) ↔
      ∀ s c t, m = s ++ c :: t → evalAtSplit φ ((p ++ [a]) ++ s) c (t ++ b :: q) = true := by
  -- A failure of the interval test is a witness in the middle segment.
  apply not_iff_not.mp
  simp only [Classical.not_forall, exists_prop, ← and_assoc]
  apply exists_in_segment m (p.length + 1) (by simp [hw]; omega)
  · intro k
    simp only [Fin.lt_def, hi, hj, List.length_append, List.length_cons]
    omega
  · intro k s c t hm hk
    rw [eval_eq_at_split φ k (u := (p ++ [a]) ++ s) (a := c) (v := t ++ b :: q)
      (by simp [hw, hm]) (by simpa only [List.length_append, List.length_singleton] using hk)]

private theorem since_at_split (φ ψ : Formula α) (u : List α) (a : α) (v : List α) :
    evalAtSplit (.since φ ψ) u a v = true ↔
      ∃ p b m, u = p ++ b :: m ∧ evalAtSplit ψ p b (m ++ a :: v) = true ∧
        ∀ s c t, m = s ++ c :: t → evalAtSplit φ ((p ++ [b]) ++ s) c (t ++ a :: v) = true := by
  simp only [evalAtSplit, eval_since, decide_eq_true_eq]
  apply exists_in_segment u 0 (by simp)
  · intro j; simp [Fin.lt_def]
  · intro j p b m hu hj
    have hp : j.val = p.length := by simpa using hj
    apply and_congr
    · rw [eval_eq_at_split ψ j (u := p) (a := b) (v := m ++ a :: v) (by simp [hu]) hp]
    · exact between_at_split φ j _ (by simp [hu]) hp (by simp [hu])

private theorem until_at_split (φ ψ : Formula α) (u : List α) (a : α) (v : List α) :
    evalAtSplit (.until φ ψ) u a v = true ↔
      ∃ m b q, v = m ++ b :: q ∧ evalAtSplit ψ ((u ++ [a]) ++ m) b q = true ∧
        ∀ s c t, m = s ++ c :: t → evalAtSplit φ ((u ++ [a]) ++ s) c (t ++ b :: q) = true := by
  simp only [evalAtSplit, eval, decide_eq_true_eq]
  apply exists_in_segment v (u.length + 1) (by simp; omega)
  · intro j
    have := j.isLt
    simp_all only [Fin.lt_def, List.length_append, List.length_cons]
    omega
  · intro j m b q hv hj
    apply and_congr
    · rw [eval_eq_at_split ψ j (u := (u ++ [a]) ++ m) (a := b) (v := q)
        (by simp [hv]) (by simpa only [List.length_append, List.length_singleton] using hj)]
    · exact between_at_split φ _ j (by simp [hv]) rfl (by simp; omega)

-- The second split matches an arbitrary position strictly between the witness
-- and the current position. Its left and right contexts retain depth k.
private theorem transfer_between {k : ℕ} {φ : Formula α}
    (ih : ∀ {l l' r r'} (a : α), cls k l = cls k l' → cls k r = cls k r' →
      evalAtSplit φ l a r = true → evalAtSplit φ l' a r' = true)
    {l l' m m' r r' : List α} (hl : cls k l = cls k l') (hm : cls (k + 1) m = cls (k + 1) m')
    (hr : cls k r = cls k r')
    (h : ∀ s c t, m = s ++ c :: t → evalAtSplit φ (l ++ s) c (t ++ r) = true) :
    ∀ s' c t', m' = s' ++ c :: t' → evalAtSplit φ (l' ++ s') c (t' ++ r') = true := by
  intro s' c t' he
  obtain ⟨s, t, hs, hleft, hright⟩ := exists_split_of_cls_succ_eq hm.symm he
  exact ih c (cls_append hl hleft.symm) (cls_append hright.symm hr) (h s c t hs)

/-- Truth at a displayed letter transfers when the surrounding classes agree.
The temporal cases use two more splits than their children. -/
private theorem exists_eval_depth (φ : Formula α) :
    ∃ d : ℕ, ∀ k ≥ d, ∀ {u u' v v' : List α} (a : α),
      cls k u = cls k u' → cls k v = cls k v' →
      evalAtSplit φ u a v = true → evalAtSplit φ u' a v' = true := by
  induction φ with
  | letter b =>
    exact ⟨0, by intros; simp_all [evalAtSplit, List.get_eq_getElem, List.getElem_append_right]⟩
  | not φ ih =>
    obtain ⟨d, h⟩ := ih
    refine ⟨d, ?_⟩
    intro k hk u u' v v' a hu hv
    simpa [evalAtSplit] using mt (h k hk a hu.symm hv.symm)
  | and φ ψ ihφ ihψ | or φ ψ ihφ ihψ =>
    obtain ⟨d, hφ⟩ := ihφ
    obtain ⟨e, hψ⟩ := ihψ
    refine ⟨max d e, ?_⟩
    intro k hk u u' v v' a hu hv
    have hp := hφ k (by omega) a hu hv
    have hq := hψ k (by omega) a hu hv
    simp only [evalAtSplit, eval_and, eval_or, Bool.and_eq_true, Bool.or_eq_true] at hp hq ⊢
    tauto
  | since φ ψ ihφ ihψ =>
    obtain ⟨d, hφ⟩ := ihφ
    obtain ⟨e, hψ⟩ := ihψ
    refine ⟨max d e + 2, ?_⟩
    intro n hn u u' v v' a hu hv
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [since_at_split]
    rintro ⟨p, b, m, he, witness, hall⟩
    obtain ⟨p', m', he', hp, hm⟩ := exists_split_of_cls_succ_eq hu he
    have hp₀ := cls_eq_of_cls_succ_eq hp
    have hv₀ := cls_cons a (cls_eq_of_cls_succ_eq (cls_eq_of_cls_succ_eq hv))
    refine ⟨p', b, m', he', ?_, ?_⟩
    · exact hψ k (by omega) b hp₀ (cls_append (cls_eq_of_cls_succ_eq hm) hv₀) witness
    · exact transfer_between (hφ k (by omega))
        (cls_append hp₀ (y := [b]) rfl) hm hv₀ hall
  | «until» φ ψ ihφ ihψ =>
    obtain ⟨d, hφ⟩ := ihφ
    obtain ⟨e, hψ⟩ := ihψ
    refine ⟨max d e + 2, ?_⟩
    intro n hn u u' v v' a hu hv
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    simp only [until_at_split]
    rintro ⟨m, b, q, he, witness, hall⟩
    obtain ⟨m', q', he', hm, hq⟩ := exists_split_of_cls_succ_eq hv he
    have hu₀ := cls_append (cls_eq_of_cls_succ_eq (cls_eq_of_cls_succ_eq hu)) (y := [a]) rfl
    have hq₀ := cls_eq_of_cls_succ_eq hq
    refine ⟨m', b, q', he', ?_, ?_⟩
    · exact hψ k (by omega) b (cls_append hu₀ (cls_eq_of_cls_succ_eq hm)) hq₀ witness
    · exact transfer_between (hφ k (by omega)) hu₀ hm (cls_cons b hq₀) hall

/-- Every LTL-definable language is star-free. -/
theorem isStarFree_language [Fintype α] (φ : Formula α) : IsStarFree φ.language := by
  obtain ⟨k, hk⟩ := exists_eval_depth φ
  obtain ⟨hfin, hclass⟩ := finite_starFree_classes (α := α) k
  -- At the last position the suffix is empty. Collect the accepting pairs
  -- of prefix class and last letter, and concatenate each class with that letter.
  let S : Set (Set (List α) × α) := {t | ∃ u, cls k u = t.1 ∧ evalAtSplit φ u t.2 [] = true}
  have hS : S.Finite := (hfin.prod (Set.finite_univ : (Set.univ : Set α).Finite)).subset
    (fun _ ⟨u, hu, _⟩ => ⟨⟨u, hu⟩, trivial⟩)
  let L := fun t : Set (List α) × α => concat t.1 {[t.2]}
  have hL t (ht : t ∈ S) : IsStarFree (L t) := by
    obtain ⟨u, hu, _⟩ := ht
    change IsStarFree (concat t.1 {[t.2]})
    rw [← hu]
    exact (hclass u).concat (IsStarFree.letter t.2)
  have last (u : List α) (a : α) : u ++ [a] ∈ φ.language ↔ evalAtSplit φ u a [] = true := by
    simp [language, accepts, evalAtSplit]
  convert starFree_bounded_union hS L hL using 1
  ext w
  simp only [Set.mem_iUnion]
  constructor
  · induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u a _ =>
      intro hw
      exact ⟨(cls k u, a), ⟨u, rfl, (last u a).1 hw⟩, u, mem_cls_self _ _, [a], rfl, rfl⟩
  · rintro ⟨⟨C, a⟩, ⟨u, rfl, he⟩, p, hp, _, rfl, rfl⟩
    exact (last p a).2 (hk k le_rfl a (mem_cls_iff.1 hp).symm rfl he)

end Formula

/-! ## The equivalence -/

/-- LTL defines exactly the star-free languages that do not contain `ε`.
(`Nonempty α` is needed because the grammar has no constants: over an empty alphabet there
are no formulas at all.) -/
theorem definable_iff_isStarFree {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    (L : Set (List α)) : Definable L ↔ IsStarFree L ∧ [] ∉ L := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hφ' : φ.language = L := hφ
    subst hφ'
    exact ⟨φ.isStarFree_language, φ.nil_not_mem_language⟩
  · rintro ⟨hL, hnil⟩
    obtain ⟨φ, hφ⟩ := Formula.exists_language_eq_diff hL
    exact ⟨φ, show φ.language = L by rw [hφ, Set.diff_singleton_eq_self hnil]⟩

end LTL
end MHA

import Game.Levels.Basics.L05_PrefixTotal

World "Basics"
Level 6
Title "Equality of languages"

namespace Automata

Introduction "
A **language** over `α` is a set of strings, `Lang α`. Languages are combined
like sets: `A ∪ B`, `A ∩ B`, and `A ⊆ B` means every string of `A` is in `B`.

Two languages are equal exactly when each is contained in the other. This is how
you'll prove most equalities of languages.

Tools:

* `constructor` splits an `↔` or an `∧` into its two parts;
* `intro w hw` proves `A ⊆ B`: take a string `w` with `hw : w ∈ A`;
* `ext w` turns `A = B` into `w ∈ A ↔ w ∈ B`;
* if `h : A ⊆ B` and `hw : w ∈ A`, then `h hw : w ∈ B`.
"

/-- `A = B ↔ A ⊆ B ∧ B ⊆ A` -/
TheoremDoc Automata.Lang.eq_iff_subset as "Lang.eq_iff_subset" in "Languages"
TheoremTab "Languages"

/-- Two languages are equal iff each is contained in the other. -/
Statement Lang.eq_iff_subset {α : Type} (A B : Lang α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  Hint "Split the `↔` with `constructor`."
  constructor
  · Hint "Assume `A = B` with `intro h`, then `rw [h]`: every language is a subset
    of itself."
    intro h
    rw [h]
    constructor
    · intro w hw
      exact hw
    · intro w hw
      exact hw
  · Hint "Take the `∧` apart: `intro h`, then `obtain ⟨hAB, hBA⟩ := h`."
    intro h
    obtain ⟨hAB, hBA⟩ := h
    Hint "Compare the strings: `ext w`, then `constructor`."
    ext w
    constructor
    · Hint (hidden := true) "`intro hw`, then `exact {hAB} hw`."
      intro hw
      exact hAB hw
    · intro hw
      exact hBA hw

NewTactic constructor intro ext
NewDefinition Automata.Lang

end Automata

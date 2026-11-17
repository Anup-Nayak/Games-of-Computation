import Game.Metadata

World "Basics"
Level 1
Title "Strings"

namespace Automata

Introduction "
An **alphabet** is a finite set of symbols. Our first alphabet is `AB`, with
the two symbols `a` and `b`.

A **string** is a finite sequence of symbols, like `aba`. Strings over `AB` are
written `⟪aba⟫` (type `⟪` as `\\<<` and `⟫` as `\\>>`). The **empty string**,
with no symbols at all, is `ε`. **Concatenation** `x ++ y` writes `y` after `x`:
`⟪ab⟫ ++ ⟪a⟫` is `⟪aba⟫`.

Every level is a theorem, proved by typing **tactics**, one per line, until no
goal is left. Two tactics to start with:

* `rw [h]` uses an equation `h : u = ⟪ab⟫` to replace `u` by `⟪ab⟫` in the goal;
* `rfl` proves `X = Y` when both sides compute to the same thing.
"

/-- If `u` is `ab`, then `u ++ a` is `aba`. -/
Statement (u : List AB) (h : u = ⟪ab⟫) : u ++ ⟪a⟫ = ⟪aba⟫ := by
  Hint "Replace `{u}` by the string it stands for: `rw [{h}]`."
  rw [h]
  Hint "Both sides are now concrete strings that compute to `⟪aba⟫`. Use `rfl`."
  rfl

Conclusion "
`rfl` is short for *reflexivity*: everything is equal to itself.
"

NewTactic rw rfl
NewHiddenTactic simp simp_all simpa aesop tauto rintro refine trivial contradiction subst
  specialize intros «show» change rwa nth_rewrite «exists» «calc» split
  split_ifs by_contra push_neg symm congr funext injection cases' grind
  induction
NewDefinition Automata.AB Automata.AB.a Automata.AB.b List.length List.reverse

end Automata

import Game.Levels.Basics.L02_Assoc

World "Basics"
Level 3
Title "Cancellation"

namespace Automata

Introduction "
If `x ++ y = x ++ z`, then `y = z`: a common beginning can be cancelled.

Again, induction on `x`. In the step, both sides start with the same symbol `a`.
Two strings `a :: s` and `b :: t` are equal exactly when `a = b` and `s = t`:

`List.cons.injEq : (a :: s = b :: t) = (a = b ∧ s = t)`

New tools:

* `rw [h₁, h₂] at h` rewrites in the assumption `h` instead of the goal;
* `obtain ⟨h₁, h₂⟩ := h` splits an assumption `h : P ∧ Q` into its two halves;
* `exact h` closes the goal with a proof `h` of exactly that statement.
"

/-- `x ++ y = x ++ z → y = z` -/
TheoremDoc Automata.Str.append_left_cancel as "Str.append_left_cancel" in "Strings"
TheoremTab "Strings"

/-- Concatenation on the left can be cancelled. -/
Statement Str.append_left_cancel {α : Type} (x y z : List α) (h : x ++ y = x ++ z) : y = z := by
  Hint "`induction' x with a x ih`"
  Branch
    induction' y with b y ih
    Hint "Induction on `y` doesn't help: the common part that has to be removed is `x`.
    Use **Retry** and do induction on `x`."
  induction' x with a x ih
  · Hint "Here `{h} : ε ++ {y} = ε ++ {z}`, and `ε ++ {y}` computes to `{y}`. So `{h}`
    already says `{y} = {z}`: `exact {h}`."
    exact h
  · Hint "Bring `{a}` to the front on both sides of `{h}`, then compare:
    `rw [List.cons_append, List.cons_append, List.cons.injEq] at {h}`."
    rw [List.cons_append, List.cons_append, List.cons.injEq] at h
    Hint "`{h}` says the first symbols agree *and* the rest agrees. Keep the second
    part: `obtain ⟨_, h'⟩ := {h}`."
    obtain ⟨_, h'⟩ := h
    Hint "The induction hypothesis turns `h'` into the goal: `exact {ih} h'`."
    exact ih h'

Conclusion "
An `_` in a pattern discards that part.
"

NewTactic exact obtain
NewTheorem List.cons.injEq

end Automata

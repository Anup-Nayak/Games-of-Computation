import Game.Levels.Basics.L01_Warmup

World "Basics"
Level 2
Title "Associativity of concatenation"

namespace Automata

Introduction "
Strings work over any alphabet `α`: a string over `α` is a list, `List α`. Every
string is either

* the empty string `ε`, or
* `a :: x`, the symbol `a` followed by the string `x`.

Concatenation is defined by recursion on the *left* string:

* `ε ++ y = y`
* `(a :: x) ++ y = a :: (x ++ y)`, which is the theorem `List.cons_append`.

Concatenation is associative: `x ++ y ++ z` means `(x ++ y) ++ z`, and it doesn't
matter where the brackets go.

Since `++` recurses on its left argument, prove this by **induction on `x`**.
`induction' x with a x ih` leaves two goals: one for `x = ε`, and one for
`x = a :: x` with the induction hypothesis `ih` about the shorter `x`.
"

/-- `x ++ y ++ z = x ++ (y ++ z)` -/
TheoremDoc Automata.Str.append_assoc as "Str.append_assoc" in "Strings"
TheoremTab "Strings"

/-- Concatenation of strings is associative. -/
Statement Str.append_assoc {α : Type} (x y z : List α) : x ++ y ++ z = x ++ (y ++ z) := by
  Hint "Start with `induction' x with a x ih`."
  Branch
    induction' y with b y ih
    Hint "Induction on `y` gets stuck: `++` is defined by looking at its *left*
    string, so knowing more about `y` doesn't let Lean compute `x ++ y`.
    Use **Retry** and do induction on `x` instead."
  Branch
    induction' z with c z ih
    Hint "Induction on `z` gets stuck: `++` is defined by looking at its *left*
    string. Use **Retry** and do induction on `x` instead."
  induction' x with a x ih
  · Hint "Here `x` is `ε`, and both sides compute to `y ++ z`. `rfl`."
    rfl
  · Hint "Move the `a` to the front on both sides with `List.cons_append`. It
    occurs three times: `rw [List.cons_append, List.cons_append, List.cons_append]`.
    Then the induction hypothesis `{ih}` matches."
    Hint (hidden := true) "`rw [List.cons_append, List.cons_append, List.cons_append, {ih}]`"
    rw [List.cons_append, List.cons_append, List.cons_append, ih]

Conclusion "
`rw` closed the goal by itself: after the last rewrite, both sides were identical.
"

NewTactic «induction'»
NewTheorem List.cons_append

end Automata

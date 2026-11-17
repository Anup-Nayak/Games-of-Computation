import Game.Levels.Basics.L07_Reverse

World "Basics"
Level 8
Title "Powers of a language"

namespace Automata

Introduction "
**Powers** of a language concatenate it with itself:

* `A ^ 0 = {ε}`, the theorem `Lang.pow_zero`;
* `A ^ (n + 1) = A ^ n * A`, the theorem `Lang.pow_succ`.

The **Kleene star** collects all powers:

`A∗ = ⋃ n, A ^ n`

so `w ∈ A∗` exactly when `w ∈ A ^ n` for some `n`. This is `Lang.mem_star`.

Prove the law of exponents, `A ^ m * A ^ n = A ^ (m + n)`. Two facts from the
library help:

* `Lang.mul_eps : A * {ε} = A`
* `Lang.mul_assoc : A * B * C = A * (B * C)`, which follows from associativity
  of strings.
"

/-- `A ^ m * A ^ n = A ^ (m + n)` -/
TheoremDoc Automata.Lang.pow_add as "Lang.pow_add" in "Languages"
TheoremTab "Languages"

/-- The law of exponents for languages. -/
Statement Lang.pow_add {α : Type} (A : Lang α) (m n : ℕ) : A ^ m * A ^ n = A ^ (m + n) := by
  Hint "`A ^ n` is defined by recursion on `n`: induction on `{n}`."
  Branch
    induction' m with m ih
    Hint "Induction on `m` gets stuck: the definition of `A ^ k` peels factors off
    the exponent `k` one at a time, and `m` sits on the *left* of `A ^ m * A ^ n`.
    Use **Retry** and do induction on `n`."
  induction' n with n ih
  · Hint "`rw [Lang.pow_zero, Lang.mul_eps]`, then both sides agree by computation (`m + 0` is `m`)."
    rw [Lang.pow_zero, Lang.mul_eps]
    rfl
  · Hint "Peel one `A` off: `rw [Lang.pow_succ]`. Then regroup with `← Lang.mul_assoc`,
    so that `{ih}` applies."
    rw [Lang.pow_succ, ← Lang.mul_assoc, ih]
    Hint "Both sides are now `A ^ ({m} + {n}) * A`, up to computation. `rfl`."
    rfl

Conclusion "
`rw [← h]` rewrites from right to left.
"

NewTheorem Automata.Lang.pow_zero Automata.Lang.pow_succ Automata.Lang.mul_eps
  Automata.Lang.mul_assoc
NewDefinition Automata.Lang.pow Automata.Lang.star

end Automata

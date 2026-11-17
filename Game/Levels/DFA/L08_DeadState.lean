import Game.Levels.DFA.L07_Append

World "DFA"
Level 8
Title "The dead state"

namespace Automata

Introduction "
Here is a second machine, `abDFA`. It accepts exactly the strings `a` and `ab`.

| state | reading `a` | reading `b` |
|---|---|---|
| `start` | `sawA` | `dead` |
| `sawA` | `dead` | `sawAB` |
| `sawAB` | `dead` | `dead` |
| `dead` | `dead` | `dead` |

It starts in `start` and accepts in `sawA` and `sawAB`.

Any wrong symbol sends it to `dead`, and nothing leads out of `dead` again.
Prove this: from `dead`, the machine stays in `dead` whatever it reads.
"

/-- `abDFA.evalFrom .dead w = .dead` -/
TheoremDoc Automata.abDFA_dead as "abDFA_dead" in "DFA"
TheoremTab "DFA"

/-- Once in `dead`, the machine stays there. -/
Statement abDFA_dead (w : List AB) : abDFA.evalFrom .dead w = .dead := by
  Hint "Induction on the string: `induction' {w} with x w ih`."
  induction' w with x w ih
  · Hint "Reading nothing, the machine stays where it is."
    rfl
  · Hint "Read the first symbol with `step`. From `dead`, every symbol leads back to `dead`."
    step
    Hint "This is the induction hypothesis."
    exact ih

Conclusion "
A state like this is called a **dead state** or a **rejecting sink**. Since
`dead` is not accepting, every string that reaches it is rejected.
"

NewDefinition Automata.abDFA Automata.ABDState

end Automata

import Game.Levels.DFA.L08_DeadState

World "DFA"
Level 9
Title "Proving a DFA correct"

namespace Automata

Introduction "
Now prove that `abDFA` accepts exactly the strings `a` and `ab`.

The plan is to look at the string one symbol at a time:

* `rcases w with _ | ⟨x, w⟩` splits on whether `w` is empty or starts with a
  symbol `x`;
* `cases x` splits on whether that symbol is `a` or `b`;
* `step` reads the symbol;
* once the machine is in `dead`, `abDFA_dead` says it stays there.

Goals about concrete strings can be checked with `decide`. In the branches
that reach `dead`, `simp` shows that the string is not `⟪a⟫` or `⟪ab⟫`, and
leaves `dead ∉ abDFA.accept`, which `decide` checks.
"

/-- `abDFA.accepts = {w | w = ⟪a⟫ ∨ w = ⟪ab⟫}` -/
TheoremDoc Automata.abDFA_correct as "abDFA_correct" in "DFA"
TheoremTab "DFA"

/-- `abDFA` accepts exactly `a` and `ab`. -/
Statement abDFA_correct : abDFA.accepts = {w | w = ⟪a⟫ ∨ w = ⟪ab⟫} := by
  Hint "An equality of languages: `ext w`, then unfold both sides with
  `rw [DFA.mem_accepts, Set.mem_setOf_eq]`."
  ext w
  rw [DFA.mem_accepts, Set.mem_setOf_eq]
  Hint "Is `{w}` empty? `rcases {w} with _ | ⟨x, w⟩`."
  rcases w with _ | ⟨x, w⟩
  · Hint "Everything here is concrete: `decide`."
    decide
  · Hint "Which symbol comes first? `cases {x}`."
    cases x
    · Hint "First symbol `a`: read it with `step`. The machine is now in `sawA`."
      step
      Hint "Is anything left? `rcases {w} with _ | ⟨y, w⟩`."
      rcases w with _ | ⟨y, w⟩
      · decide
      · cases y
        · Hint "`aa…` leads to `dead`. Read the symbol, then use `rw [abDFA_dead]`."
          step
          rw [abDFA_dead]
          Hint "`simp` shows the string can't be `⟪a⟫` or `⟪ab⟫`. Then `decide`
          checks that `dead` is not accepting."
          simp
          decide
        · Hint "`ab` so far: the machine is in `sawAB`. Is anything left?"
          step
          rcases w with _ | ⟨z, w⟩
          · decide
          · Hint (hidden := true) "Every symbol after `ab` leads to `dead`:
            `step`, `rw [abDFA_dead]`, `simp`, `decide`."
            step
            rw [abDFA_dead]
            simp
            decide
    · Hint "A string starting with `b` goes straight to `dead`."
      step
      rw [abDFA_dead]
      simp
      decide

Conclusion "
To check a machine, you followed every way a string can start, until either the
string ended or the machine reached `dead`.
"

NewTheorem Set.mem_setOf_eq

end Automata

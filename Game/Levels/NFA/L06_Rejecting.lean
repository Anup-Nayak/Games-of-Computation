import Game.Levels.NFA.L05_PathCons

World "NFA"
Level 6
Title "Rejecting a string"

namespace Automata

Introduction "
An NFA accepts a string when *some* path ends in an accepting state. So when
does it **reject** a string?

Exactly when *every* path from the start state, reading that string, ends in a
state that is not accepting. One bad path is not enough to reject. All of them
must fail.

Prove this for every NFA. Remember that `f ∉ A` means `f ∈ A → False`, so you
can `intro` it, and a proof of `¬ P` can be applied to a proof of `P`.
"

/-- `w ∉ M.accepts ↔ ∀ f, M.Path M.start w f → f ∉ M.accept` -/
TheoremDoc Automata.NFA.not_mem_accepts_iff as "NFA.not_mem_accepts_iff" in "NFA"
TheoremTab "NFA"

/-- An NFA rejects a string iff every path reading it ends outside the accepting states. -/
Statement NFA.not_mem_accepts_iff {α σ : Type} (M : NFA α σ) (w : List α) :
    w ∉ M.accepts ↔ ∀ f, M.Path M.start w f → f ∉ M.accept := by
  Hint "Two directions: `constructor`."
  constructor
  · Hint "Assume the string is rejected, and take any path that ends in an
    accepting state: `intro h f hpath hf`."
    intro h f hpath hf
    Hint "That path would make `{w}` accepted, which contradicts `{h}`:
    `exact {h} ⟨{f}, {hf}, {hpath}⟩`."
    exact h ⟨f, hf, hpath⟩
  · Hint "Now assume every path fails, and suppose `{w}` were accepted:
    `intro h hw`."
    intro h hw
    Hint "Take the accepting path apart: `obtain ⟨f, hf, hpath⟩ := hw`."
    obtain ⟨f, hf, hpath⟩ := hw
    Hint "`{h}` says this path can't end in an accepting state:
    `exact {h} {f} {hpath} {hf}`."
    exact h f hpath hf

Conclusion "
This is the difference between DFAs and NFAs in one line. A DFA has one run, so
it rejects when that run fails. An NFA rejects only when *all* its paths fail.
"

end Automata

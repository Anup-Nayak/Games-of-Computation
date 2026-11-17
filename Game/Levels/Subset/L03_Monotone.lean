import Game.Levels.Subset.L02_Track

World "Subset"
Level 3
Title "More states in, more states out"

namespace Automata

Introduction "
If the subset machine starts from a bigger set of states, it can only reach
more states after one symbol, never fewer. In other words, its step is
**monotone**: if `S ⊆ T`, then the next set from `S` is contained in the next
set from `T`.

Recall `NFA.mem_toDFA_step`: `r` is in the next set from `S` exactly when some
`p ∈ S` can move to `r`.
"

/-- `S ⊆ T → M.toDFA.step S x ⊆ M.toDFA.step T x` -/
TheoremDoc Automata.NFA.toDFA_step_mono as "NFA.toDFA_step_mono" in "Subset"
TheoremTab "Subset"

/-- A bigger set of states leads to a bigger next set. -/
Statement NFA.toDFA_step_mono {α σ : Type} (M : NFA α σ) {S T : Set σ} (x : α)
    (h : S ⊆ T) : M.toDFA.step S x ⊆ M.toDFA.step T x := by
  Hint "A subset: take a state in the left set with `intro r hr`."
  intro r hr
  Hint "`{hr}` says some state of `{S}` moves to `{r}`. Take it apart:
  `obtain ⟨p, hp, hmove⟩ := {hr}`."
  obtain ⟨p, hp, hmove⟩ := hr
  Hint "The same `{p}` works for `{T}`, because `{p} ∈ {S} ⊆ {T}`. `{h} {hp}` is a
  proof of `{p} ∈ {T}`: `exact ⟨{p}, {h} {hp}, {hmove}⟩`."
  exact ⟨p, h hp, hmove⟩

Conclusion "
The same holds for whole runs: starting from more states can only lead to more
states, whatever string is read.
"

end Automata

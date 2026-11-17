import Game.Levels.Basics.L06_LangEq

World "Basics"
Level 7
Title "Reversing a concatenation"

namespace Automata

Introduction "
Two operations on languages:

* **concatenation** `A * B`, often written `AB`: all strings `u ++ v` with
  `u ∈ A` and `v ∈ B`. So `w ∈ A * B` means `∃ u ∈ A, ∃ v ∈ B, w = u ++ v`;
* **reversal** `Aᴿ`: the reverses of the strings of `A`. So `w ∈ Aᴿ ↔ wᴿ ∈ A`,
  which is `Lang.mem_rev`.

Reversing a concatenation swaps the order: `(A * B)ᴿ = Bᴿ * Aᴿ`. For strings:

* `List.reverse_append : (x ++ y)ᴿ = yᴿ ++ xᴿ`
* `List.reverse_reverse : xᴿᴿ = x`

`have h : P := by …` proves a fact `P` and adds it to your assumptions.
"

/-- `(A * B)ᴿ = Bᴿ * Aᴿ` -/
TheoremDoc Automata.Lang.rev_mul as "Lang.rev_mul" in "Languages"
TheoremTab "Languages"

/-- The reverse of a concatenation is the concatenation of the reverses, swapped. -/
Statement Lang.rev_mul {α : Type} (A B : Lang α) : (A * B)ᴿ = Bᴿ * Aᴿ := by
  Hint "An equality of languages: `ext w`, then `constructor`."
  ext w
  constructor
  · intro h
    Hint "Unfold the reversal in `{h}`: `rw [Lang.mem_rev] at {h}`."
    rw [Lang.mem_rev] at h
    Hint "`{h}` says `{w}ᴿ` splits into a string of `A` and a string of `B`:
    `obtain ⟨u, hu, v, hv, huv⟩ := {h}`."
    obtain ⟨u, hu, v, hv, huv⟩ := h
    Hint "Since `{w}ᴿ = {u} ++ {v}`, the string `{w}` itself is `{v}ᴿ ++ {u}ᴿ`. Prove it:
    `have hw : {w} = {v}ᴿ ++ {u}ᴿ := by rw [← List.reverse_append, ← {huv}, List.reverse_reverse]`."
    have hw : w = vᴿ ++ uᴿ := by rw [← List.reverse_append, ← huv, List.reverse_reverse]
    Hint "`{v}ᴿ` is in `Bᴿ`, because reversing it gives back `{v} ∈ B`:
    `have hv' : {v}ᴿ ∈ Bᴿ := by rw [Lang.mem_rev, List.reverse_reverse]; exact {hv}`."
    have hv' : vᴿ ∈ Bᴿ := by rw [Lang.mem_rev, List.reverse_reverse]; exact hv
    Hint (hidden := true) "The same for `{u}ᴿ ∈ Aᴿ`."
    have hu' : uᴿ ∈ Aᴿ := by rw [Lang.mem_rev, List.reverse_reverse]; exact hu
    Hint "Now give the split of `{w}`: `exact ⟨{v}ᴿ, hv', {u}ᴿ, hu', hw⟩`."
    exact ⟨vᴿ, hv', uᴿ, hu', hw⟩
  · intro h
    Hint "Unpack the concatenation, substituting `{w}`:
    `obtain ⟨x, hx, y, hy, rfl⟩ := {h}`."
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    Hint "Unfold the reversals in both: `rw [Lang.mem_rev] at {hx} {hy}`."
    rw [Lang.mem_rev] at hx hy
    Hint "In the goal, unfold the reversal and reverse the concatenation:
    `rw [Lang.mem_rev, List.reverse_append]`."
    rw [Lang.mem_rev, List.reverse_append]
    Hint "`{y}ᴿ ∈ A` and `{x}ᴿ ∈ B`, in the right order:
    `exact ⟨{y}ᴿ, {hy}, {x}ᴿ, {hx}, rfl⟩`."
    exact ⟨yᴿ, hy, xᴿ, hx, rfl⟩

Conclusion "
For a single string, `(x ++ y)ᴿ = yᴿ ++ xᴿ`. This level shows the same law holds
for whole languages.
"

NewTactic «have»
NewTheorem Automata.Lang.mem_rev List.reverse_append List.reverse_reverse
NewDefinition Automata.Lang.rev Automata.Lang.concat

end Automata

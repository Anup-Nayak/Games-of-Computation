import Game.Levels.Basics.L08_Powers

World "Basics"
Level 9
Title "Closure under concatenation"

namespace Automata

Introduction "
**Final level of this world.** Concatenating two strings of `A∗` gives a string of
`A∗`, and every string of `A∗` arises this way. So

`A∗ * A∗ = A∗`.

* `⊆`: if `u ∈ A ^ m` and `v ∈ A ^ n`, then `u ++ v ∈ A ^ m * A ^ n`, which is
  `A ^ (m + n)` by `Lang.pow_add`.
* `⊇`: `w = w ++ ε`, and `ε ∈ A ^ 0`.

`Lang.mem_star : w ∈ A∗ ↔ ∃ n, w ∈ A ^ n`. `rw [h] at h₁ h₂ ⊢` rewrites in two
assumptions and the goal at once. `use n` proves `∃ n, …` by naming the witness.
"

/-- `A∗ * A∗ = A∗` -/
TheoremDoc Automata.Lang.star_mul_star as "Lang.star_mul_star" in "Languages"
TheoremTab "Languages"

/-- The Kleene star is closed under concatenation. -/
Statement Lang.star_mul_star {α : Type} (A : Lang α) : A∗ * A∗ = A∗ := by
  ext w
  constructor
  · intro h
    Hint "Unpack the concatenation, substituting `{w}`:
    `obtain ⟨u, hu, v, hv, rfl⟩ := {h}`."
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    Hint "Unfold the stars everywhere: `rw [Lang.mem_star] at {hu} {hv} ⊢`."
    rw [Lang.mem_star] at hu hv ⊢
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    Hint "Which power is `{u} ++ {v}` in? `use {m} + {n}`."
    use m + n
    Hint "By the law of exponents: `rw [← Lang.pow_add]`, then give the split."
    rw [← Lang.pow_add]
    exact ⟨u, hm, v, hn, rfl⟩
  · intro h
    Hint "Write `{w}` as `{w} ++ ε`. First, `ε ∈ A∗`:
    `have he : ε ∈ A∗ := by rw [Lang.mem_star]; use 0; rfl`."
    have he : ε ∈ A∗ := by
      rw [Lang.mem_star]
      use 0
      rfl
    Hint "`exact ⟨{w}, {h}, ε, he, by rw [List.append_nil]⟩`"
    exact ⟨w, h, ε, he, by rw [List.append_nil]⟩

Conclusion "
**World complete.** From the definitions alone:

* concatenation of strings is associative;
* prefixes of the same string are comparable, and a prefix as long as the string is the string;
* languages are equal iff each contains the other;
* concatenation distributes over union;
* `A ^ m * A ^ n = A ^ (m + n)` and `A∗ * A∗ = A∗`.

Next: machines that recognise languages.
"

NewTheorem Automata.Lang.mem_star List.append_nil

end Automata

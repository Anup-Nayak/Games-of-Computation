import Game.Levels.Basics.L03_Cancel

World "Basics"
Level 4
Title "Prefixes"

namespace Automata

Introduction "
`x` is a **prefix** of `y`, written `x ≼ y`, when `y` is `x` followed by something:

`x ≼ y  ⟺  ∃ t, y = x ++ t`

Being a prefix is **transitive**: if `x ≼ y` and `y ≼ z`, then `x ≼ z`.

* `obtain ⟨u, rfl⟩ := h` unpacks `h : x ≼ y` and *substitutes* `y = x ++ u`
  everywhere;
* `use t` proves `∃ t, …` by naming the witness `t`;
* theorems you have proved can be used like assumptions: `Str.append_assoc x u v`
  is a proof of `x ++ u ++ v = x ++ (u ++ v)`.
"

/-- `x ≼ y → y ≼ z → x ≼ z` -/
TheoremDoc Automata.Str.IsPrefix.trans as "Str.IsPrefix.trans" in "Strings"
TheoremTab "Strings"

/-- Being a prefix is transitive. -/
Statement Str.IsPrefix.trans {α : Type} {x y z : List α} (h₁ : x ≼ y) (h₂ : y ≼ z) : x ≼ z := by
  Hint "Unpack the first prefix: `obtain ⟨u, rfl⟩ := {h₁}`."
  obtain ⟨u, rfl⟩ := h₁
  Hint "And the second: `obtain ⟨v, rfl⟩ := {h₂}`."
  obtain ⟨v, rfl⟩ := h₂
  Hint "The longest string is now `{x} ++ {u} ++ {v}`. What follows `{x}` in it? `use {u} ++ {v}`."
  Branch
    use v ++ u
    Hint "The order is wrong: in `{x} ++ {u} ++ {v}`, the string `{u}` comes before `{v}`.
    Use **Retry** and `use {u} ++ {v}`."
  use u ++ v
  Hint "This is associativity, which you proved: `exact Str.append_assoc {x} {u} {v}`."
  exact Str.append_assoc x u v

NewTactic use
NewDefinition Automata.Str.IsPrefix

end Automata

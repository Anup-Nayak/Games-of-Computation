import Game.Levels.Basics.L04_PrefixTrans

World "Basics"
Level 5
Title "Comparability of prefixes"

namespace Automata

Introduction "
If `x` and `y` are both prefixes of the same string `z`, one of them is a prefix
of the other: `x ≼ y ∨ y ≼ x`. Picture both as initial segments of `z`; the
shorter one is a prefix of the longer one.

Proving this needs **induction on `x`**, and the induction hypothesis must work
for *any* `y` and `z`, since both shrink when you remove the first symbol. Use
`induction' x with a x ih generalizing y z`.

More tools:

* `left` / `right` choose a side of an `∨`;
* `rcases y with _ | ⟨b, y⟩` splits on whether `y` is `ε` or `b :: y`;
* `List.cons.injEq : (a :: x = b :: y) = (a = b ∧ x = y)`: two non-empty
  strings are equal exactly when their first symbols and their tails are;
* `⟨s, h⟩` proves an `∃` by giving the witness `s` and a proof `h`.
"

/-- `x ≼ z → y ≼ z → x ≼ y ∨ y ≼ x` -/
TheoremDoc Automata.Str.IsPrefix.total as "Str.IsPrefix.total" in "Strings"
TheoremTab "Strings"

/-- Two prefixes of the same string are comparable. -/
Statement Str.IsPrefix.total {α : Type} {x y z : List α} (hx : x ≼ z) (hy : y ≼ z) :
    x ≼ y ∨ y ≼ x := by
  Hint "`induction' x with a x ih generalizing y z`"
  Branch
    induction' x with a x ih
    · left
      exact ⟨y, rfl⟩
    rcases y with _ | ⟨b, y⟩
    · right
      exact ⟨a :: x, rfl⟩
    Hint "Stuck: `{ih}` only talks about the original `y` and `z`, but you'll need
    it for the *tails* of `y` and `z`. Use **Retry** and add `generalizing y z`."
  induction' x with a x ih generalizing y z
  · Hint "`ε` is a prefix of everything. Choose the left side and give the witness:
    `left`, then `exact ⟨{y}, rfl⟩`."
    left
    exact ⟨y, rfl⟩
  · Hint "Is `{y}` empty? `rcases {y} with _ | ⟨b, y⟩`."
    rcases y with _ | ⟨b, y⟩
    · Hint "`ε` is a prefix of everything, so take the right side."
      right
      exact ⟨a :: x, rfl⟩
    · Hint "Unpack both prefixes: `obtain ⟨s, hs⟩ := {hx}` and `obtain ⟨t, ht⟩ := {hy}`."
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      Hint "Both describe `{z}`. Substitute `{hs}` into `{ht}`, bring the first symbols
      to the front, and compare:
      `rw [{hs}, List.cons_append, List.cons_append, List.cons.injEq] at {ht}`."
      rw [hs, List.cons_append, List.cons_append, List.cons.injEq] at ht
      Hint "`{ht}` says the first symbols agree and the tails match. Take it apart,
      substituting the symbols: `obtain ⟨rfl, hxy⟩ := {ht}`."
      obtain ⟨rfl, hxy⟩ := ht
      Hint "The tails `{x}` and `{y}` are both prefixes of `{x} ++ {s}`. Apply the
      induction hypothesis: `obtain h | h := {ih} ⟨{s}, rfl⟩ ⟨{t}, {hxy}⟩`."
      obtain h | h := ih ⟨s, rfl⟩ ⟨t, hxy⟩
      · Hint "Put the symbol back in front: `left`, `obtain ⟨u, hu⟩ := {h}`, then
        `exact ⟨u, by rw [hu, List.cons_append]⟩`."
        left
        obtain ⟨u, hu⟩ := h
        exact ⟨u, by rw [hu, List.cons_append]⟩
      · right
        obtain ⟨u, hu⟩ := h
        exact ⟨u, by rw [hu, List.cons_append]⟩

Conclusion "
The key was `generalizing y z`: removing the first symbol changes *all three*
strings, so the induction hypothesis had to hold for every `y` and `z`.
"

NewTactic left right rcases

end Automata

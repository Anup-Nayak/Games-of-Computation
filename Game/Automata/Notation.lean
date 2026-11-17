import Mathlib.Data.Set.Basic
import Mathlib.Order.SetNotation
import Mathlib.Tactic.DeriveFintype

/-!
# Textbook notation

Strings over the alphabet `{a, b}` are shown as `⟪aba⟫`, the empty string as `ε`,
length as `|x|`, reversal as `xᴿ`. These notations can also be *typed*.
-/

namespace Automata

/-- The alphabet `{a, b}`. -/
inductive AB | a | b
  deriving DecidableEq, Repr, Fintype

end Automata

open Lean in
/-- `⟪aba⟫` is the string `aba` over the alphabet `{a, b}`, i.e. `[AB.a, AB.b, AB.a]`. -/
syntax (name := abStr) "⟪" ident "⟫" : term

open Lean Elab Term in
@[term_elab abStr] def elabAbStr : TermElab := fun stx expected? => do
  let s := stx[1].getId.toString
  let mut out : Array (TSyntax `term) := #[]
  for c in s.toList do
    match c with
    | 'a' => out := out.push (← `(Automata.AB.a))
    | 'b' => out := out.push (← `(Automata.AB.b))
    | _ => throwErrorAt stx[1] "⟪…⟫ strings may only contain the letters a and b"
  elabTerm (← `(([$out,*] : List Automata.AB))) expected?

/-- `ε` is the empty string. -/
notation "ε" => ([] : List _)

/-- `|x|` is the length of the string `x`. -/
macro:max (name := strLengthNotation) atomic("|" noWs) x:term noWs "|" : term => `(List.length $x)

/-- `xᴿ` is the string `x` read backwards. -/
postfix:max "ᴿ" => List.reverse

open Lean PrettyPrinter Delaborator SubExpr

/-- Read off `aba` from `[AB.a, AB.b, AB.a]`, if the list is a concrete string over `AB`. -/
partial def abString? (e : Expr) : Option String :=
  match e.getAppFnArgs with
  | (``List.nil, #[_]) => some ""
  | (``List.cons, #[_, hd, tl]) => do
      let c ← match hd with
        | .const ``Automata.AB.a _ => some 'a'
        | .const ``Automata.AB.b _ => some 'b'
        | _ => none
      let rest ← abString? tl
      some (String.mk (c :: rest.toList))
  | _ => none

@[delab app.List.cons] def delabAbString : Delab := do
  let some s := abString? (← getExpr) | failure
  `(⟪$(mkIdent (Name.mkSimple s))⟫)

@[delab app.List.nil] def delabNil : Delab := do
  `(ε)

@[app_unexpander List.length] def unexpLength : PrettyPrinter.Unexpander
  | `($_ $x) => `(|$x|)
  | _ => throw ()

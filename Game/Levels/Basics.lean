import Game.Levels.Basics.L01_Warmup
import Game.Levels.Basics.L02_Assoc
import Game.Levels.Basics.L03_Cancel
import Game.Levels.Basics.L04_PrefixTrans
import Game.Levels.Basics.L05_PrefixTotal
import Game.Levels.Basics.L06_LangEq
import Game.Levels.Basics.L07_Reverse
import Game.Levels.Basics.L08_Powers
import Game.Levels.Basics.L09_StarStar

World "Basics"
Title "Strings and Languages"

Introduction "
Automata read **strings** and recognise **languages**. This world defines both
and proves their basic properties.

* A **string** `x : List α` is a finite sequence of symbols from an alphabet `α`.
* `ε` is the empty string.
* `x ++ y` is the concatenation of `x` and `y`.
* `|x|` is the length of `x`.
* `xᴿ` is the reverse of `x`, the same symbols in the opposite order.
* `x ≼ y` says `x` is a prefix of `y`: `y = x ++ z` for some string `z`.
* A **language** `A : Lang α` is a set of strings.
* `Aᴿ` is the reverse of `A`: the reverses of its strings.
* `A * B` is the concatenation of languages: all `u ++ v` with `u ∈ A` and `v ∈ B`.
* `A ^ n` is a power of `A`: `A ^ 0 = {ε}` and `A ^ (n + 1) = A ^ n * A`.
* `A∗` is the Kleene star of `A`: `⋃ n, A ^ n`.
"

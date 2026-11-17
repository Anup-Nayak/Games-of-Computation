import Game.Levels.DFA.L01_Run
import Game.Levels.DFA.L02_Accepts
import Game.Levels.DFA.L03_Decide
import Game.Levels.DFA.L04_Counterexample
import Game.Levels.DFA.L05_FlipFlip
import Game.Levels.DFA.L06_OnlyB
import Game.Levels.DFA.L07_Append
import Game.Levels.DFA.L08_DeadState
import Game.Levels.DFA.L09_ABCorrect
import Game.Levels.DFA.L10_IfThenElse
import Game.Levels.DFA.L11_Parity
import Game.Levels.DFA.L12_Language

World "DFA"
Title "Deterministic Automata"

Introduction "
A **deterministic finite automaton** is the simplest kind of computer: finitely
many states, no memory beyond the current state, and one fixed move for each
symbol it reads.

In this world you'll run machines, check what they accept, refute false claims,
and finally prove *exactly* which language a machine recognises.
"

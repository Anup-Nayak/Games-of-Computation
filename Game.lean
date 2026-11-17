import Game.Levels.Basics
import Game.Levels.DFA
import Game.Levels.NFA
import Game.Levels.Closure
import Game.Levels.Subset
import Game.Levels.NonRegular

Title "Games of Computation"
Introduction "
Prove the classic results about finite automata and regular languages,
one level at a time.
"
Info "
A game on finite automata and regular languages, built with lean4game.
"
Languages "en"
CaptionShort "Finite automata, proved"
CaptionLong "Learn DFAs, NFAs, closure properties and non-regularity by proving them in Lean."

-- Non-regular languages come after the closure properties.
Dependency Closure → NonRegular

MakeGame

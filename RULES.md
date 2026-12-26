# Which Yatzy?

This proof uses the [rules defined in Lean](Yatzy.lean). A game has 15 turns. Each turn starts by rolling five fair six-sided dice. After the first or second roll, either score immediately or keep any subset and reroll the rest. Dice with equal faces can be split. Keeping all five consumes a roll. The third roll must be scored.

Choose one unused box to fill, in any order. A box can score zero. After all 15 boxes are filled, add 50 points if the total for Ones through Sixes is at least 63.

| Box | Points |
|---|---|
| Ones through Sixes | Sum of all dice showing that face |
| One pair | Twice the highest face occurring at least twice |
| Two pairs | Two dice each from the highest two distinct pairs |
| Three of a kind | Three times the highest face occurring at least three times |
| Four of a kind | Four times the highest face occurring at least four times |
| Full house | All five dice, with exactly three of one face and two of another |
| Small straight | 15 for 1, 2, 3, 4, 5 |
| Large straight | 20 for 2, 3, 4, 5, 6 |
| Chance | Sum of all five dice |
| Yatzy | 50 for five of a kind |

A missing combination scores zero. For example, 1, 2, 3, 6, 6 scores 12 in One Pair and zero in Two Pairs. Five sixes score 50 in Yatzy, 24 in Four of a Kind and zero in both Full House and Two Pairs.

The objective is to maximize expected points from an empty card. There is no opponent, joker rule or extra award for repeated Yatzys.

# Proof guide

## How the equality is proved

1. **Start with the original game.** [Yatzy.lean](Yatzy.lean) defines the ordered dice, all 32 physical keeps, scoring and legal histories. Each possible play uses an initial draw and 45 further five-die slots. Unused dice are ignored. The resulting integer payoff sum has a common denominator of `6^230`. The policy called `greedy` maximizes the entire remaining expected return at each move.
2. **Change the units.** [YatzyPadding.lean](YatzyPadding.lean) and [YatzyTurns.lean](YatzyTurns.lean) prove the equivalence to a turn recurrence with three five-die slots per turn. Its denominator is `6^225`. The extra unused draw in the original game accounts for a factor of 7,776 in the numerator as well.
3. **Prove a second evaluator correct.** [Certified.lean](Certified.lean) implements the recurrence using arrays. [DiceProof.lean](DiceProof.lean) and [YatzyRoll.lean](YatzyRoll.lean) prove that the grouped draws have exactly the right multiplicities. [TableProof.lean](TableProof.lean) proves that scoring from a representative upper subtotal leads to the correct next bonus class. [TurnProof.lean](TurnProof.lean) uses these results and [MaxProof.lean](MaxProof.lean) to prove equality by induction. It covers both rerolls and immediate scoring. Keeping all five dice preserves the option to score the current hand. The proof uses the verified [finite facts](VerifiedFacts.lean) defined in [FactData.lean](FactData.lean).
4. **Compare the full integers.** [Compare.lean](Compare.lean) evaluates this proven implementation and the existing [compressed solver](YatzyExact.lean) from the empty card. It checks equality before division or rounding. This proves their starting values agree. It makes no claim that every internal entry in the older solver is correct.
5. **Return to the original policy.** [YatzyNumber.lean](YatzyNumber.lean) derives the integer quotient. [EndToEnd.lean](EndToEnd.lean) proves `referenceMass = optimumMass`, rescales to the original denominator, and combines legality, optimality and rounding in `Yatzy.Exact.end_to_end`.

## Trust and scope

The finite enumeration and full integer comparison use Lean's `native_decide`. This trusts the Lean native compiler and runtime in addition to the proof kernel. The script prints the final axiom dependencies. There are no proof placeholders or custom axioms. The result applies to the rules in [Yatzy.lean](Yatzy.lean). The standalone floating-point C++ implementation and learned policies are outside this certificate.

## Prior work

[Larsson and Sjöberg (2012)](https://ansjob.github.io/kexjobb.pdf) report 248.63. Their [scorePair implementation](https://github.com/ansjob/optimalt-yatzy/blob/master/src/main/java/se/kth/ansjobmarcular/ScoreCard.java#L405-L423) retains the first pair's points if no second pair exists. For example, 1, 2, 3, 6, 6 earns 12 in Two Pairs there and zero under the Lean rules. [precisit’s solver](https://github.com/precisit/yatzy-solver) already identifies this discrepancy and reports 248.4399894 under the matching rules. [Wästlund (2017)](https://wastlund.blogspot.com/2017/06/yatzy.html) also gives 248.44.

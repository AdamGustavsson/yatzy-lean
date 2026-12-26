# Independent verification checklist

1. **Identify the sources.** Use a fresh clone, record `git rev-parse HEAD`, and confirm `git status --porcelain` is empty. For a shared ZIP, ask the sender for the commit ID and compare the files with that revision if you have access.
2. **Review the claim.** Compare [the rules](RULES.md) to `points`, `payoff`, `legal`, `reroll`, `step` and `start` in [Yatzy.lean](Yatzy.lean). Check the policy quantifier in [EndToEnd.lean](EndToEnd.lean). The policy sees past states and moves, with no access to future dice.
3. **Review the build.** Read [verify](verify) and [check-yatzy.sh](check-yatzy.sh). For an isolated check use a disposable machine with Lean 4.19.0 already installed, disconnect it from the network and run `./check-yatzy.sh`. Native compilation executes code from this checkout.
4. **Rebuild.** For a complete run with a log, use Bash and preserve the exit code.

   ```bash
   set -o pipefail
   ./verify 2>&1 | tee verification.log
   ```

5. **Confirm success.** Require exit code zero and the final line `End-to-end proof passed.` The [audit module](Audit.lean) type-checks the advertised claim and prints the dependencies of three named theorems. The script rejects any different dependency set, including `sorryAx`.

## What the numbers mean

`policyMass` sums scores over all ordered draws. The original game uses one initial five-die roll plus 45 five-die slots, so the common denominator is 6²³⁰. Dividing by this denominator yields expected points. Integer rounding after multiplying by one million gives 248439989. The integer comparison in [Compare.lean](Compare.lean) happens before any rounding.

## Expected dependencies

| Axiom | Role |
|---|---|
| `propext` | Propositional extensionality |
| `Classical.choice` | Classical choice |
| `Quot.sound` | Quotient soundness |
| `Lean.ofReduceBool` | Accepts a Boolean calculation evaluated by native Lean code |

The last entry matters for reviewers who require kernel-only proofs. Here the exact calculations depend on the compiler, runtime and machine. Repeating the build on a different architecture is a useful independent check.

## Troubleshooting

- If Lean reports a version mismatch, use Elan with the checked-in `lean-toolchain` or put the matching Lean 4.19.0 bin directory first on PATH.
- If the system is under memory pressure, use `LEAN_JOBS=2 ./verify`. This limits the full comparison.
- A successful `checks` run covers the structural proof. Only the default command checks the complete result.
- When reporting a run, include the commit ID, operating system, CPU architecture, Lean version, command, elapsed time, final axiom list and exit code. Remove personal paths and any credentials from logs.

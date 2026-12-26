# The optimal expected score in Scandinavian Yatzy

**248.439989 points**, rounded to six decimal places. Lean 4 proves that a legal strategy achieves this expected score and that no legal deterministic strategy can do better, even with access to the full history.

```text
248.43998937785 ≤ optimal expected score < 248.43998937786
```

This is the expected final score in solitaire, with five independent fair dice and all 32 ways of holding individual dice. See the [rules](RULES.md), the [final theorem](EndToEnd.lean) and the [proof guide](PROOF.md).

**[Full GitHub Actions proof passed](https://github.com/AdamGustavsson/yatzy-lean/actions/runs/51949636416)** on [commit 6793377](https://github.com/AdamGustavsson/yatzy-lean/tree/6793377ce7ceae650872068f6a5bba6f6b13e632) in 9 minutes 47 seconds. The Ubuntu x86-64 runner used Lean 4.19.0, compared both full integer scores and checked the final axiom list. The public run page shows the status. GitHub may require sign-in for detailed logs.

<details>
<summary>Verification log excerpt</summary>

```text
Evaluating both 15-turn integer masses
…
'Yatzy.Exact.end_to_end' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Yatzy.Exact.optimal_interval' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
'Yatzy.Exact.equivalence' depends on axioms: [propext, Classical.choice, Lean.ofReduceBool, Quot.sound]
End-to-end proof passed.
```

</details>

## Verify from a clean checkout

On macOS or Linux, including Ubuntu under WSL, run the following. No GitHub account is required.

```sh
git clone https://github.com/AdamGustavsson/yatzy-lean.git
cd yatzy-lean
./verify
```

If you downloaded the [source ZIP](https://github.com/AdamGustavsson/yatzy-lean/archive/refs/heads/main.zip), open a terminal in the extracted folder and run `sh verify`. If your extractor drops executable permissions, first run `chmod +x check-yatzy.sh verify`.

The verifier uses [Lean 4.19.0](lean-toolchain) and its standard library. With no Lean on PATH, it downloads a SHA-256 checked Elan installer and the pinned Lean release into a temporary directory. This needs internet access, curl, tar, sha256sum or shasum, and a few GB of free space. On macOS, install the Command Line Tools if the linker asks for them. The bootstrap supports x86-64 and ARM64 macOS and glibc Linux.

With Lean 4.19.0 and leanc already installed, you can run `./check-yatzy.sh` offline. The script copies the Lean sources to a fresh directory, builds the native code there and removes the build directory on exit. It reads no saved results, model weights or solver tables.

**Allow time for two CPU-intensive computations.** The exact comparison alone took about nine minutes on an Apple M5. Slower machines may take substantially longer. There can be several minutes without output. Use `LEAN_JOBS=4 ./verify` to limit the comparison to four Lean threads.

A complete run exits with status zero and prints

```text
End-to-end proof passed.
```

### Run on GitHub

Browse the [public verification runs](https://github.com/AdamGustavsson/yatzy-lean/actions/workflows/verify.yml). With write access, open **Actions → Verify Yatzy → Run workflow**, select a branch or tag and keep the default `proof` mode. The [workflow](.github/workflows/verify.yml) runs on demand on Ubuntu. Its log shows the exact commit ID and Lean output. It consumes GitHub Actions minutes when invoked.

### Share a fixed revision

For a reproducible review, send a source archive and its checksum. This keeps Git history and credentials out of the archive. From a clean checkout, run

```sh
git rev-parse HEAD
git archive --format=zip --prefix=yatzy-lean/ -o ../yatzy-lean.zip HEAD
shasum -a 256 ../yatzy-lean.zip
```

Record the full commit ID alongside the checksum. On Linux, `sha256sum` works in place of `shasum -a 256`.

## What to inspect

| Question | Where to look |
|---|---|
| Are these the rules I play? | [Scoring and legal moves](Yatzy.lean) |
| What does Lean actually prove? | [End-to-end statement](EndToEnd.lean) and [independent statement check](Audit.lean) |
| Why can the computation use sorted dice and fewer scorecards? | [Proof guide](PROOF.md) |
| Which calculations require native execution? | [Finite checks](VerifiedFacts.lean) and [full integer comparison](Compare.lean) |
| How can I report a reproduction? | [Reviewer checklist](VERIFY.md) |

### Other commands

- `./verify checks` proves the structural results and runs finite checks. It skips the final numerical comparison.
- `./verify fraction` prints one evaluator’s unreduced integer ratio. This is a calculation only.

### Trust boundary

Lean's `native_decide` trusts the native compiler and runtime in addition to the proof kernel. The verifier checks the dependencies of the final result against an explicit list of four axioms. See [VERIFY.md](VERIFY.md) for details. The proof covers the stated Lean game and the optimal starting value. It makes no claim about neural players or external solvers.

AI assistance was used extensively to develop the Lean proofs, build scripts and documentation. Independent review of the definitions and reproduction of the calculation are welcome.

## License

[MIT License](LICENSE) © 2026 Adam Gustavsson.

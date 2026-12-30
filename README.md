# Drag Rewriting — formal proofs in Coq

Companion to *Drag Rewriting* by Nachum Dershowitz, Jean-Pierre Jouannaud, and Fernando Orejas. The numbering follows the technical report with **Pushouts** in Appendix B.4.

The development covers the algebra of drags, sharing, the soundness and completeness of staged rewriting, the encoding of term rewriting in both directions, and finite colimits of drags.

## Where to start

| Technical report | Coq source | Declaration |
|---|---|---|
| Theorem 89, equivalence with joinability | [FullRewriting.v](Formal/FullRewriting.v) | `theorem92` |
| Lemma 90, soundness | [FullRewriting.v](Formal/FullRewriting.v) | `soundness93` |
| Lemma 91, completeness | [FullCalculus.v](Formal/FullCalculus.v) | `completeness91` |
| Theorem 93 and Lemma 94, term rewriting | [SectionEight.v](Formal/SectionEight.v) | `Theorem93`, `Lemma94`, `correspondence` |
| Theorem 103, finite colimits | [ColConclusions.v](Formal/ColConclusions.v) | `decision_exact` |
| Proposition 106, a span with no weak pushout | [NoPushout.v](Formal/NoPushout.v) | `counterexample` |
| Theorem 107, pushouts as finite colimits | [ColObstruction.v](Formal/ColObstruction.v), [ColUniversal.v](Formal/ColUniversal.v) | `cycle_bars`, `exp_colimit` |
| Proposition 112, failure of pullback stability | [CategoryPlus.v](Formal/CategoryPlus.v) | `regular_failure` |

The [proof index](Formal/Proof_Index.md) matches the report to the Coq declarations. Some identifiers and source comments retain earlier numbering. The [verification guide](VERIFICATION.md) distinguishes machine-checked results from written arguments. The [supplementary note](Supplement/Stage_Interpretation.pdf) explains the passage from the staged calculus to physical switchboards and the normal-form argument.

## Reproduce the checks

Use Python 3 and **Coq 8.20.1** with its standard library. Put `coqc`, `coqdep`, and `coqchk` on the search path. The scripts use only the Python standard library and run locally. Start in the directory containing this README.

### Check the distribution

Before rebuilding, verify the [file checksums](SHA256SUMS) on Linux with `sha256sum -c SHA256SUMS` or on macOS with `shasum -a 256 -c SHA256SUMS`.

### Replay the two examples from Appendix C

```sh
python3 Examples/replay.py
```

The first computation returns `CoconeOnly 2`, a two-vertex cocone in a case with no weak colimit. The second returns `ColimitOfSize 4`, a four-vertex pushout. The [recorded output](Examples/Replay.txt) also gives the assumption check for `ColTests.fresh_child`, which distinguishes the two constant children.

### Check all proofs

```sh
python3 Formal/verify.py
```

The verifier builds in an empty temporary directory, prints types and assumptions, runs `coqchk`, and repeats the cycle argument in a separate build. It regenerates the audit files and reports under `Formal/`. Parallel jobs can finish in a different order, so the log checksum may change after a successful run. To use one worker, run `JOBS=1 python3 Formal/verify.py`.

## Verification on December 30, 2026

The [main build](Formal/Verification.txt) checked 3,189 proofs and 28 other declarations. The [cycle build](Formal/Cycles/Cycle_Verification.txt) checked five more proofs. Coq reported all 3,222 declarations closed under the global context. Both kernel checks passed. The examples reproduced the recorded output.

The [main statements](Formal/Main_Results.txt) show the precise hypotheses. Theorem 89 uses confluence, a test on the equations, and soundness of the rule variants. The normal-form decision procedures also require an effective normalizer.

## Licenses

The Coq proofs (`*.v`) and Python scripts (`*.py`) are available under the [MIT License](LICENSE).

The accompanying documentation, including the proof index, verification reports, and supplementary note, is licensed under [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/). Please credit the Drag Rewriting contributors and identify the release you used.

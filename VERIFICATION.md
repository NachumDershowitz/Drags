# Finding and checking the proofs

## Verification results

Coq 8.20.1 compiled 215 proof modules in an empty directory. The audit checked 3,189 named proofs and 28 additional declarations. All 3,217 were closed under the global context. A separate check covered the five proofs on reachable cycles. Both kernel checks succeeded. The theorem types give their hypotheses, including confluence or the availability of a normalizer where required.

- [Main verification log and source hashes](Formal/Verification.txt)
- [All audited types and assumptions in the main build](Formal/Proof_Statements.txt)
- [Separate cycle log](Formal/Cycles/Cycle_Verification.txt) and [cycle statements](Formal/Cycles/Cycle_Statements.txt)
- [Index to the main text](Formal/Proof_Index.md) and [main declarations](Formal/Main_Results.txt)

## Rewriting

Theorem 89 and Lemmas 90–91 are formalized by `FullRewriting.theorem92`, `FullRewriting.soundness93` and `FullCalculus.completeness91` for the staged relation. The rule, test, and confluence hypotheses are explicit. The constructor `FullCalculus.apply_board` uses `FullBalance.all_bound` on both sides. The product clause for equations still allows partial extensions. `BlockStage.lemma87_occurrences` proves the physical composition result. `FullStage.lemma90_total` proves that the combined rule extensions are full. The [two-page stage note](Supplement/Stage_Interpretation.pdf) gives the written passage from arbitrary stages back to physical boards up to indexed sharing.

The normal-form tests in `FullRewriting.ordered_decision` and `FullRewriting.some_bijection_decision` require an effective normalizer with the indicated properties. The correspondence of term steps with the specified drag extensions is developed in `SectionEight.Theorem93`, `SectionEight.Lemma94` and `SectionEight.correspondence`. See Theorem 93 and Lemma 94 in the technical report. The criterion for direct term steps following Lemma 94 is a written consequence of Appendix A.6. [DirectTerm.v](Formal/DirectTerm.v) checks the construction with possibly partial extensions.

In Section 7, an index in a list of pairs of owners supplies a common name for the two occurrences. The list of surviving pairs records the allowed choice of names in equation (3), up to renaming. The record called `BlockStage.residual` in Coq checks that the list accounts for the output roots, uses only allowed pairs, and has the required multiplicities. The physical operation of Definition 80 is checked independently. The [proof note](Supplement/Stage_Interpretation.pdf) explains this distinction and the normal-form argument.

## Condition (0) and Appendix A.6

The six modules below contain 58 named proofs. Their [types and assumption checks](Formal/Occurrence_Statements.txt) also appear in the main audit.

- [FullCounterexample.v](Formal/FullCounterexample.v) verifies both patterns, the common context, compatibility, total wiring, surjectivity onto the context, saturation of the pattern roots and both products. It proves that no bijection exists between the output roots and that no residual pairing is possible.
- [FullBalance.v](Formal/FullBalance.v) proves agreement of sprout labels and indegrees under full instantiation. Given the residual pairing, it proves agreement of root and edge counts at surviving context vertices and balance of the resulting pairing.
- [FullStage.v](Formal/FullStage.v) proves that a pattern sprout is free after composition exactly when neither stage binds it. The physical restaging lemma retains full binding on both patterns.
- [FullCalculus.v](Formal/FullCalculus.v) checks the staged version of the last result of Appendix A.6. The unrestricted and restricted congruences have the same generating equations. The restricted one admits sums separately. Confluence and the tests apply to the restricted steps, and soundness assumes that all rule variants belong to the restricted congruence.
- [FullRewriting.v](Formal/FullRewriting.v) proves Theorem 89 for full rule applications and the congruence of Definition 74. It also proves the two decision criteria under the stated normalizer hypothesis.
- [FullSignature.v](Formal/FullSignature.v) gives the corresponding result for a fixed signature and checks preservation of the arity conditions.

The report gives written arguments for the marker construction, the open examples and the sufficiency of the two realization criteria. The correspondence between stages and physical boards uses the accompanying stage note and the preservation result above.

## Appendix A

The [completeness guide](Formal/TestUpgrade.md) explains the reduction to total deletion and the witness test. The formalization proves sufficiency for the staged calculus. The converse reduction to all partial-deletion comparisons, the version with exactly one more copy than internal root occurrences, and the proof that the guarded test itself is a congruence use the written arguments in the report.

Theorem 99 uses the two reductions to closed classes. The files RootOrbit.v, RootViews.v, and RootCompare.v treat the successful pairings, the existence test, and their count. RootLocal.v gives the local uniqueness version in Corollary 100. Their [statements and assumptions](Formal/Appendix_Statements.txt) are included.

## Appendix B

The [category guide](Formal/CategoryPlus.md) describes the constructions. The [statements for the appendices](Formal/Appendix_Statements.txt) and [finite colimit statements](Formal/Integrated_Statements.txt) give their types.

| Claim | Formal entry points |
|---|---|
| Theorem 101, joint epimorphisms | `CategoryPlusEpi.joint_epimorphism_iff` |
| Theorem 102, retract and generation | `CategoryPlusColimit.canonical_retract`, `CategoryPlusColimit.colimit_iff_generated` |
| Theorem 103, the three possible outcomes | `ColDecision.decide_colimit`, `ColConclusions.decision_exact` |
| Vertex and incidence conditions, value closure | `ColClose.solve_rigid`, `ColRigid.build_quotient`, `ColValues.solve_values` |
| Small cocone and reachable cycle | `ColObstruction.compact_cone`, `ColObstruction.cycle_bars` |
| Constructed colimit, cardinality and lower bound | `ColUniversal.exp_colimit`, `ColConclusions.construction_size`, `ColConclusions.size_optimal` |
| Theorem 104 and independent excesses | `ColSize.weak_incidence_minimum`, `ColSize.weak_exactly_minimal`, `ColMinima.independent_excess` |
| Theorem 105, size of the quotient and extremal spans | `ColSharpMax.provisional_unique`, `ColBounds.expansion_bound`, `ColSharpMax.sharp_maximum` |
| Proposition 112, failure of pullback stability | `CategoryPlus.regular_failure` |
| Examples in Appendix C | `ColMinimaTests.v` and `ColTests.v` |

The decision function receives proofs of the object and arrow conditions for a finite list of generators. The implementation handles both the absence of a cocone and the existence of a cocone with no weak colimit. In the universal case it returns the constructed object, the maps, and the universal property. The global maximum theorem ranges over signatures of bounded arity. The polynomial-time estimate for the finite tests is a written argument. The code does not measure execution cost.

## Appendix C

The [replay](Examples/Replay.v) checks the final two entries of the colimit table and the assumptions of the fresh-child proof. The [recorded output](Examples/Replay.txt) gives the two expected outcomes. See [the build instructions](README.md) to repeat the checks.

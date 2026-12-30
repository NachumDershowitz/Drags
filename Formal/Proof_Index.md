# Guide to the formal proofs

The numbers and source lines refer to the separate *Drag Rewriting* technical report with Pushouts in Appendix B.4. The source lines count from the first line of the report’s LaTeX file. Some Coq identifiers and comments retain earlier numbers. `FullRewriting.theorem92` is the staged version of Theorem 89. The scope column describes how the declarations relate to the report. The supplementary notes give the written arguments used in making that comparison.

Search for the full identifier in `Proof_Statements.txt` or, for `PushoutCycles`, in `Cycles/Cycle_Statements.txt`. The files give the types and the output of the assumption checks. The development also contains earlier results for maps that preserve whole fibers.

| Report | Source line | Result or definition | Coq declarations | Scope |
|---|---|---|---|---|
| 10 | 765 | Quotient existence and uniqueness | `Sharing.Lemma10`, `Sharing.compare_spec` | Includes finite bisimilarity testing and the quotient signature. |
| 13 | 883 | Consequences of sharing | `Sharing.Prop13_equimorphism`, `Sharing.Prop13_labels` | Variable support and the multiset of root labels are preserved. |
| 15 | 971 | Quotient morphism | `QuotientMap.lemma15` | The proof bijects individual occurrences in the quotient fibers. |
| 17 | 1030 | Edge injection | `Category.edge17` | Internal injectivity fixes the source and argument index. |
| 19 | 1059 | Strict monomorphisms | `Category.proposition19`, `Category.strict_characterization` | Both cancellation directions use the stated object restriction. |
| 21 | 1169 | Preservation and demi-edges | `NumericPreservation.proposition21_formula`, `NumericPreservation.preservation_iff`, `Category.proposition21` | The numerical fiber formula yields the unique source demi-edge. |
| 28 | 1490 | Composition of morphisms | `Category.lemma28`, `RenamingIso.isomorphism_iff`, `RenamingIso.renaming_induces_iso`, `RenamingIso.fixed_variables` | Includes the characterization of isomorphisms by renamings. |
| 29 | 1545 | Category and full subcategory | `Category.category29`, `TreeIso.covered` | Ranked trees are objects. They inherit the same morphisms. |
| 33 | 1661 | Parallel composition | `Sums.lemma33`, `SumFamily.compatible_pair` | The part relation fixes indegrees. Disjoint sums preserve sharing. |
| 37 | 1726 | Wire order | `Wiring.wire_partial_order` | Acyclicity gives antisymmetry of reflexive reachability. |
| 39 | 1753 | A single wire | `Wiring.elementary`, `Wiring.indegree_preserved` | Surviving vertices retain their indegrees. |
| 40 | 1762 | Maximal first wire | `Wiring.maximal_residual` | The residual board is valid after removing a maximal origin. |
| 43 | 1981 | Evaluation of a board | `Wiring.runs_exist`, `Wiring.run_agrees`, `Wiring.run_unique` | All allowed evaluation orders agree on the carrier. |
| 44 | 1999 | Resolution and staging | `Wiring.staging`, `Wiring.converse_staging`, `Wiring.final_counts`, `Wiring.resolution_determines_output` | Includes exact charges, indexed exits and both staging directions. |
| 47 | 2133 | Pointed values under wiring | `Sharing.Lemma47_coherent`, `Sharing.Lemma47_pointwise` | Checks one coherent board and pointwise comparison of two. |
| 48 | 2186 | Quotient board | `QuotientBoard.Lemma48` | Keeps the edge condition on commutation with the quotient. |
| 49 | 2223 | Sharing and wiring | `Sharing.Lemma49_values`, `Sharing.Lemma49_by_class` | Tests the charge separately on each final value class. |
| 50 | 2268 | Sharing and product | `ProductSharing.Lemma50` | Transfers the wiring result to products on the given sums. |
| 51 | 2286 | Wiring morphism | `Matching.Lemma51`, `Matching.Lemma51_matching` | Builds the preserving weak arrow and its occurrence assignment. |
| 52 | 2325 | Coherence of a union | `Sharing.Lemma52` | Checks both implications, including chains crossing the two boards. |
| 57 | 2399 | Matching completion | `Matching.Lemma57`, `Matching.Lemma57_sum` | Constructs a disjoint completion, including unused root occurrences. |
| 59 | 2454 | Composition | `Wiring.composition`, `SumFamily.compatible_pair` | Describes each product on the compatible sum and its survivors. |
| 60 | 2506 | Reconstruction | `Reconstruction.Proposition60` | Computes reachability and reconstructs the original finite carrier. |
| 61 | 2529 | Sharing under sum and product | `Sums.theorem61_sum`, `Sums.theorem61_product`, `ProductSharing.Theorem61_per_variable` | Allows overlap and checks the per-variable sufficient condition. |
| 62 | 2564 | Sum laws | `SumFamily.lemma62_family`, `SumFamily.sum_roots`, `Sums.lemma62_laws` | Covers all parenthesizations of jointly compatible finite families. |
| 63 | 2579 | Product laws | `Product.regroup`, `Product.regroup_back`, `Product.product_exchange`, `Product.empty_forces_identity`, `Product.isolated_all` | Includes both identities and the restriction on reintroducing vertices. |
| 65 | 2657 | Distributivity | `Distribution.theorem65` | Safety yields the two restricted products and their intersection. |
| 69 | 2735 | Atomic decomposition | `Expressions.theorem69`, `Product.atomic_product`, `Atoms.atomic_decomposition` | Constructs the expression and checks its evaluation, including cycles. |
| 71 | 2779 | Bijections of root occurrences | `OccurrencePairing.sharing_iff_occurrences` | Relates sharing with named roots to the pairing of individual occurrences. |
| 73 | 2819 | Compatible extensions | `BlockCounts.exact_residual`, `BlockLegacy.whole_extension`, `BlockConverse.whole_converse` | Includes the residual counts and the case of bijections carrying whole fibers to whole fibers. |
| 73(0) | 2843 | Full extensions | `FullBalance.all_bound`, `FullCounterexample.compatible`, `FullCounterexample.exact_products`, `FullCounterexample.no_occurrence_bijection`, `FullCounterexample.no_residual` | Total binding and consumption of every pattern root still permit unequal numbers of residual roots. |
| 80 | 3071 | Rewrite witnesses | `OccurrenceInner.physical_inner`, `FullCalculus.stages_local` | The constructor `FullCalculus.apply_board` requires `FullBalance.all_bound` on both sides. The passage back to a switchboard up to indexed sharing is explained by hand on page 2 of the stage note. |
| 84 | 3169 | Uniqueness up to sharing | `PhysicalUnique.physical_uniqueness`, `OccurrenceUnique.theorem84_occurrences` | The match fixes the right targets of context wires. |
| 87 | 3264 | Monotonicity | `BlockStage.lemma87_occurrences`, `FullStage.lemma90_total`, `BlockLoads.block_additivity` | Stages the physical boards, tracking loads by pairs of targets. |
| 89 | 3522 | Church–Rosser modulo sharing | `FullRewriting.theorem92`, `FullRewriting.ordered92`, `FullSignature.fixed92`, `FullSignature.signature92` | Full rewrite steps and the congruence of Definition 74, including the fixed-signature version. See the stage note. |
| 90 | 3542 | Soundness | `FullRewriting.soundness93` | Rule variants satisfy the congruence with the specified root pairing. |
| 91 | 3554 | Completeness | `FullCalculus.completeness91`, `OccurrenceInner.physical_inner`, `FullCalculus.stages_local` | Uses confluence and the hypothesis on the equations. The formal proof uses the staged relation. |
| §7.4 | 3755 | Deciding equality | `FullRewriting.ordered_decision`, `FullRewriting.some_bijection_decision` | Assumes a procedure computing normal forms on indexed sharing classes. The second declaration searches over bijections. |
| 92 | 3841 | Matching at a term position | `TermsForward.NamedTrees.lemma92_direct` | Uses a fresh nonvariable pattern and a one-hole context. |
| 93 | 3868 | Term step to drag step | `SectionEight.Theorem93`, `MaxCopies.max_copy_counts` | The literal pair, a common supply, and both disjoint sums with the exact spare copies. |
| 94 | 3903 | Drag step to term step | `SectionEight.Lemma94`, `SectionEight.Lemma94_instances`, `SectionEight.correspondence` | Reads terms at the designated heads and recovers a step at the original position. |
| A.6 | 4448 | Sprouts, balance and composition | `FullBalance.same_sprout_indegree`, `FullBalance.context_profile`, `FullBalance.total_application_balanced`, `FullStage.lemma90_total` | These prove necessary invariants and physical restaging. The constructions for the converse implications are written proofs. |
| A.6 | 4555 | Completeness with full instantiation | `FullCalculus.completeness91`, `FullCalculus.full_completeness` | Confluence and the presentation test concern restricted rewriting. Equality of the two generated theories also uses the rule hypothesis in the restricted theory. |
| 106 | 4909 | A span with no weak pushout | `NoPushout.counterexample` | Includes the preserving inclusions, a cocone, and the failure of a weak pushout. |
| 107 | 4991 | Pushout criterion | `ColConclusions.decision_exact`, `ColObstruction.cycle_bars`, `ColUniversal.exp_colimit` | A span is a finite diagram with two generating arrows. The general solver treats this case. The separate cycle proof in `Cycles/` uses the earlier path bound. |
| 108 | 5063 | Linear arms and the classification of signatures | Written proof | Both deductions are proved in Section B.4. |

The [stage note](../Supplement/Stage_Interpretation.pdf) explains the interpretation of the staged proof. The [verification guide](../VERIFICATION.md) covers Appendices A through C.

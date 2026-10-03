# Smooth integral geometry of the actual reflex-prime fixed quotient

The explicit integral fixed quotient over the original modular basePrime now satisfies ICMGeometry.IsSmoothIntegralModel relative to the constructed fixed-algebra generic candidate. Its structure morphism is proved smooth and surjective, and its actual generic-fibre isomorphism is over the exact reflex-prime generic base. This establishes the three finite-model geometry clauses for that candidate. It does not identify the candidate with a canonical Shimura model, construct an all-level extension property, or close the final transfer/output.

## Proved route

StandardModularFixedQuotientEtale derives algebra finite presentation from the actual finite free basis 1,C. Together with the already proved fpqc torsor this proves that the actual invariant projection is finite, etale and surjective, with no finite-presentation or Noetherian assumption. It also proves smoothness of the cover over the original reflex prime and surjectivity of the fixed model using the exact factorization and actual nonempty cover fibres.

StandardModularCyclotomicFixedBaseChange proves the exact identity C = -(2B+C)(2ζ+1), using the existing coordinate relation and existing cycMap. The coordinate U=2B+C is invariant. The pair 1,ζ is proved linearly independent and spanning over the actual deck invariants from the existing basis 1,C. Comparing with the scalar-extended cyclotomic basis proves the canonical multiplication isomorphism E tensor_R S ≃ A as E-algebras. Its forward formula is exactly e tensor s ↦ cycMap(e)·s. No desired base-change equality or isomorphism is supplied.

StandardModularReflexFixedSmoothModel proves the cover smooth over the actual finite-etale cyclotomic base. The preceding multiplication isomorphism supplies the genuine hypothesis of the existing faithfully-flat BASE descent theorem. Thus the actual fixed algebra is smooth over the original base ring. Transport along the proved basePrime localization equivalence gives smoothness over the original reflex-prime local ring. The theorem reflexFixedIntegralModel_isSmoothIntegralModel combines this with the proved surjectivity and exact generic comparison.

This use of base descent does not assume a source-etale smoothness-descent theorem. No inverse-limit Noetherianity or strict-henselization theory is used.

## Verification

The three new leaves passed focused Lean 4.28.0 checks. Their nine printed closures contain only propext, Classical.choice and Quot.sound; their accepted logs have no warnings. Six necessary existing leaves passed unchanged: integral level-three Smooth, Fibre and Model, FineLevelThreeComponentField, IntegralComponentBase, and IntegralLevelThreeCyclotomic. ComponentBase has one pre-existing unnecessary-simpa warning. Source, recursive project-input and artifact hashes were matched before freezing. All full prerequisite receipts remain locally preserved; the public ledger is scoped to this consumer. No full repository build or CI result is claimed.

## Remaining boundaries

The target of the generic comparison is the explicitly constructed and algebraically complex-uniformized fixed-ring candidate. Identification with an independently supplied canonical Shimura scheme remains unproved. The old actualModularBoundary still erases levels and cannot receive this nontrivial enlarged quotient by relabeling. General-base elliptic moduli representability, its descent and canonical Hecke/reciprocity obligations remain separate work.

IsSmoothIntegralModel does not include an extension property. The genuine all-level source, its retained finite-transition presentation and extension property are not constructed by these finite-model theorems. Healthiness, live legacy source-component assumptions, and integration into the source-faithful compact-quotient output remain open. The prior two mechanical extraction consumers remain explicitly uncompiled; this round does not validate them. No source-input count, final O, M1 or Target M closure is claimed.

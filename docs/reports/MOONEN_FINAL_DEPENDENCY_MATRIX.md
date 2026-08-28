> **STATUS ROLLBACK.**  The headline verdicts in this document are withdrawn.
> `PROJECT_STATUS.md` is authoritative.  Every Moonen-facing endpoint in this
> repository is classified **blueprint**: it specifies what must be supplied to
> prove the corresponding claim and is quantified over abstract semantic
> signatures whose meaning the caller chooses.  Read "proved", "resolved",
> "closed" or "final" below as "blueprint" unless `PROJECT_STATUS.md` says
> otherwise.  Target M (actual Shimura-theoretic instantiation) is open.

# Moonen final dependency matrix

Status in this matrix is current.  Historical open classifications elsewhere
are superseded where they concern the same conditional endpoints.

## Problem 5.9.4

1. **Concrete public theorem.**
   `VasiuICM.DerivedCentreGeometry.vasiu_lemma_3_1_6` (exported through
   `RequestProject.MoonenDerivedCentreCore`).
2. **Source objects constructed internally.**
   The split-torus character map, its finite character-cokernel consequence,
   the product of connected-centre and derived closures, the finite central
   intersection, the central quotient, and the canonical map from that quotient
   to the full schematic closure.
3. **Exact external theorem interfaces.**
   `SplitTorusCharacterMap.DiagonalizableKernelTheorem` and
   `DerivedCentreGeometry.StandardTheorems`: identification of the character
   kernel as finite flat, existence and reductivity of the finite central
   quotient, properness, fibrewise closedness, the finite-closed criterion,
   closure minimality, and transport of reductivity across an isomorphism.
4. **Source-specific instantiation complete?** No.  The character-lattice core
   is internal, but the named SGA 3 quotient/properness/closure interfaces are
   parameters.
5. **Precise scope.** Conditional proof of the formalized form of Vasiu Lemma
   3.1.6 / Problem 5.9.4 for `DerivedCentreGeometry` data.

## Claim 5.9.2

1. **Concrete public theorem.**
   `VasiuICM.moonen_claim_5_9_2_from_actual_corrected_source` in
   `RequestProject.MoonenClaim592ActualSourceCore`.
2. **Source objects constructed internally.**
   The corrected AE.3 finite affine amalgam diagram, typed pairwise overlaps,
   full overlap equalities, nilpotent alignment evidence, and the resulting
   `AE3CorrectedGlobalClosureData`.
3. **Exact external theorem interfaces.**
   `AE3CoordinateOverlapIsomorphismTheorem`,
   `AE3ActualTripleCocycleTheorem`, and
   `VasiuAE3ActualStandardDescentTheorems`: AUTss/maximal-torus and SGA 3
   recovery, affine-group effectivity, smooth/reductive descent, and schematic
   closure identification.
4. **Source-specific instantiation complete?** The corrected AE.3 source
   package and assembly are formalized; the named standard recovery and descent
   interfaces remain parameters.
5. **Precise scope.** The corrected AE.3 source package, not the original
   uncorrected argument and not an unrestricted closure theorem.

## Claim 5.9.5

1. **Concrete public theorem.**
   `VasiuICM.goodHodgeCover_classicalAdjoint` in
   `RequestProject.MoonenGoodHodgeCoverClassicalAdjointCore`; its recursive core
   is `VasiuICM.goodHodgeCover_finiteProduct`.
2. **Source objects constructed internally.**
   At each leaf, the common central/derived product candidate or the
   nontrivial-`A_l` scalar-plus-PEL candidate with its actual two-torus map.  At
   each internal node, the direct-sum alternating form, product additive
   carrier, product lattice, product symplectic group, and product embedding are
   constructed.  `ClassicalAdjointFactorization` is a nonempty finite tree whose
   product nodes are actual product adjoint data.
3. **Exact external theorem interfaces.**
   `SimpleClassicalGoodCoverTheoremInterfaces` supplies the candidate-indexed
   Deligne/Hodge/adjoint/reflex, representation, integral-model, PEL, and
   central-extension theorems.  `IteratedHodgeQuasiProductTheoremInterfaces`
   supplies the actual Hodge quasi-product and fixed-semantic product
   reflex/isogeny/integral/hyperspecial/central-extension theorem at every node.
4. **Source-specific instantiation complete?** No.  The candidates and finite
   fold are internal, while those standard interfaces are explicit parameters.
   Their first-principles construction remains the open item
   `good_hodge_covers_from_first_principles_complete`.
5. **Precise scope.** Nonempty finite products of the formalized simple
   classical adjoint source packages.  This does not silently assert all
   abelian-type adjoint data treated by Vasiu.

## Residual preabelian passage

1. **Concrete public theorem.**
   `VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5` in
   `RequestProject.Conditional.PreabelianCorrectedPassage`.  The lower-level
   cover-accepting theorem is
   `preabelian_integralCanonicalModel_from_goodCover_p_ge_5`; the one-factor
   corollary is
   `preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5`.
2. **Source objects constructed internally.**
   The finite-product classical good cover, finite-level source tower,
   source pro-étale normalization, source smoothness and extension facts, and
   the sequential target conclusion are assembled in Lean.
3. **Exact external theorem interfaces.**
   The simple and iterated-product interfaces listed for Claim 5.9.5;
   `GSTActualFiniteLevelSupplierTheorem` (density and purity consumer),
   `FiniteEtaleSystemToProEtaleTheorem`,
   `ActualSourceNormalizationDescentTheorems`, and the four typed target
   interfaces: target pro-étale/open-closed transfer, target smoothness,
   target extension-property transfer, and final target ICM recognition.
4. **Source-specific instantiation complete?** No.  The formal assembly is
   complete, but density/purity, inverse-limit/descent, and the four exact GST
   target geometry interfaces remain parameters.
5. **Precise scope.** Residual passage at `p ≥ 5` from the formalized nonempty
   finite-product classical adjoint package.  Target geometry remains an exact
   source boundary; no conclusion is claimed for a broader abelian-type class.

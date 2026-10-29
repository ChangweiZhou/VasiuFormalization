# Focused finite-production hypothesis review

Source-only review, 2026-10-29. No compilation, source-body edits, or broad cone audit.

Findings:
- FiniteTransferDataV3 and ActualFiniteProductionV2 do not require finite-level EP. Their finite IsSmoothIntegralModel inputs consist only of smoothness, surjectivity and the generic-fibre over equation.
- AllLevelCoverWithEP requires an actual finite-transition pro-etale presentation and EP on its composite structure morphism, not full Mathlib Smooth on an infinite-level object.
- withTestClasses retains actual generic carriers, structure maps and finite maps literally. It does not identify healthy regularity with smoothness or automatically install smoothTestClass.
- ActualFiniteProduction derives coverFiniteGeometry.surjective from the cover-to-base surjectivity and finite base surjectivity. Its normalization is supplied by the checked presentation theorem, and pro-etale cover status is produced from the explicit etale/surjective hypotheses.
- Scope caveat: the supplied HealthyRegularTestClass remains an arbitrary predicate constrained by healthy_of_smooth; it may itself be smoothTestClass. Thus EP is relative to that supplied class. These constructors do not prove that this predicate coincides with Vasiu's full geometric healthy-regular class. Do not market the retag alone as that identification.
- Existing CoverModelPresentation.model_smooth is redundant in this consumer because toBase_etale and baseFiniteGeometry.smooth also yield it. It is not a newly hidden assumption, circular EP, or an inconsistency.
- The production constructor remains conditional on its displayed finite models, generic identifications, presentation, all-level EP objects, healthy/integral projection data, tower and connectedness. This review neither constructs those leaves nor asserts whole P0 completion.

Exact reviewed bytes (SHA-256):
- `source-drafts/p0-migration/StandardModularFiniteTransferDataV3.lean`: `ec353de9e08cb366e5e2da9a0e5fa3ab2678fe9bb30ca20811657fcab43d6bf8`
- `source-drafts/p0-migration/StandardModularActualFiniteProductionV2.lean`: `d4e0cdd6e505c2a686a27b85732f237f10a5cc0e2b7c784a2971bef868c38b0c`
- `vasiu-rebuilt3-20261027/RequestProject/Vasiu/ModelGeometryBoundaryTestClass.lean`: `76857772491500f02385eb671f7db593578492796c6ed98fdf012ba8d5630da4`
- `vasiu-rebuilt3-20261027/RequestProject/Conditional/AllLevelCoverWithEP.lean`: `5f5c80f33b0143bd63b2859018545a8a81356c8041514a22266f4a5fd34dd626`
- `vasiu-rebuilt3-20261027/RequestProject/Conditional/IntegralCanonicalModelGeometry.lean`: `5dac42c93e73b6e6c1a745c4c624f20362d4d9bd169197f01fecf6a3db1b7d98`
- `vasiu-rebuilt3-20261027/RequestProject/Vasiu/StandardModularFiniteCoverPresentation.lean`: `90fc0d40f03ef2c8ae6afb9a7d1b791af29a9f3dad1bbd18073d05775f0b7815`

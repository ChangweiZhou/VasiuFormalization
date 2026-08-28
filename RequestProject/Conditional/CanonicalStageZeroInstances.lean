import RequestProject.Verified.TwoGroupTowerBaseEndpoints

/-!
# Stage-zero Noetherian and finiteness instances (new-prompt Prompt 2, §7)

The completed adjacent finiteness theorem `canonicalAdjacentFinite` requires
`IsNoetherianRing (T.StageRing 0)` and `Module.Finite (T.StageRing 0) B`.  These
are derived here from the invariant-ring data `Dquot : FiniteGroupQuotientData
A B G`, the Noetherianity of the source base `A`, and module-finiteness of `B`
over `A`, via the true zero-stage equivalence `T.zeroBaseAlgEquiv Dquot`.

They are provided as reusable helpers so the assembly `ofGlobalTwoGroupTower`
does not ask the caller for these derived instances separately.
-/

namespace VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

/-- **Stage-zero Noetherianity (Prompt 2, §7).**  When the source base `A` is a
Noetherian ring, the zero invariant stage `A_0 = B^G` is Noetherian, since it is
`A`-algebra isomorphic to `A` via `T.zeroBaseAlgEquiv Dquot`. -/
theorem TwoGroupTower.stageZero_isNoetherian (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G) [IsNoetherianRing A] :
    letI := T.stageBaseAlgebra (A := A) 0
    IsNoetherianRing (StageRing T 0) := by
  letI := T.stageBaseAlgebra (A := A) 0
  exact isNoetherianRing_of_ringEquiv A (T.zeroBaseAlgEquiv Dquot).toRingEquiv

/-- **Stage-zero-to-top module finiteness (Prompt 2, §7).**  `B` is module-finite
over the zero invariant stage `A_0 = B^G`, transported from module-finiteness of
`B` over `A` along the zero-stage equivalence. -/
theorem TwoGroupTower.stageZero_to_top_moduleFinite (T : TwoGroupTower B G)
    (Dquot : FiniteGroupQuotientData A B G) :
    letI := T.stageBaseAlgebra (A := A) 0
    Module.Finite (StageRing T 0) B := by
  letI := T.stageBaseAlgebra (A := A) 0
  letI : Algebra (StageRing T 0) B := (stageIncl T 0).toAlgebra
  haveI : IsScalarTower A (StageRing T 0) B := T.stageIncl_isScalarTower 0
  haveI : Module.Finite A B := Dquot.finite
  exact Module.Finite.of_restrictScalars_finite A (StageRing T 0) B

end VasiuICM.Verified

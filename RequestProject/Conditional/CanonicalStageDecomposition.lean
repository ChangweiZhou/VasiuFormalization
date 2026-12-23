import RequestProject.Conditional.SingletonHenselianDecomposition
import RequestProject.Conditional.CanonicalCompletedStageEndpoints

/-!
# The canonical stage decomposition family (new-prompt Prompt 2, §4–§6)

This module assembles, for the padded canonical raw completed stages
`CanonicalRawCompletedStage T p R i`, the per-stage henselian finite-algebra
decomposition, its factor functoriality, and its normal-factor package:

* At stage `0` the whole raw stage is `R` (`canonicalStageZeroWholeEquiv`), so the
  singleton henselian decomposition of §1–§3 applies.
* At positive stages the standard decomposition/functoriality/normal-factor data
  are supplied as an explicit narrow input
  (`CanonicalPositiveStageDecompositionData`, §5).

The two are combined by cases on `i = 0` (`canonicalStage*`, §6).
-/

namespace VasiuICM.Conditional

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 2000000

open scoped TensorProduct
open VasiuICM.Verified

variable {A B G : Type*} [CommRing A] [CommRing B] [Group G] [Finite G]
  [MulSemiringAction G B] [Algebra A B] [SMulCommClass G A B]

section PositiveStage

variable (T : TwoGroupTower B G) (p : Ideal A) [p.IsPrime]
  (R : Type*) [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [Algebra (Localization.AtPrime p) R]

-- Lean 4.31: structure field universes are no longer inferred; name the factor universe.
universe uCPF in
/-- **Narrow positive-stage standard decomposition data (Prompt 2, §5).**

For the current assembly round this bundles *only* the henselian factor
decomposition, its functoriality, and its normal-factor package at each positive
stage.  It contains no stage maps, sections, actions, invariant identities,
injectivity, finiteness of adjacent maps, selected-factor comparisons, or
étaleness.  Padded post-terminal stages `i > T.n` are permitted for now
(recorded as an interface redundancy). -/
structure CanonicalPositiveStageDecompositionData where
  /-- Henselian factor decomposition at each positive stage. -/
  decomposition : ∀ i, 0 < i →
    HenselianFiniteAlgebraDecomposition.{_, _, uCPF} R (CanonicalRawCompletedStage T p R i)
  /-- Factor functoriality at each positive stage. -/
  functoriality : ∀ i (hi : 0 < i),
    HenselianFactorFunctoriality (decomposition i hi)
  /-- Normal-factor package at each positive stage. -/
  normalFactors : ∀ i (hi : 0 < i),
    NormalLocalFactorPackage (decomposition i hi)

end PositiveStage

section Combine

variable (T : TwoGroupTower B G) (Dquot : FiniteGroupQuotientData A B G)
  (p : Ideal A) [p.IsPrime]
  (R : Type*) [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [hdomR : IsDomain R] [hicR : IsIntegrallyClosed R]
  [Algebra (Localization.AtPrime p) R]
  (posData : CanonicalPositiveStageDecompositionData T p R)

-- Lean 4.31: structure field universes are no longer inferred; name the factor universe.
universe uSDB in
/-- **Bundled stage decomposition data** for a single carrier `C`: the henselian
decomposition together with its factor functoriality and normal-factor package.
Bundling the three keeps every case of the `i = 0` split internally consistent,
avoiding cross-definition unification. -/
structure StageDecompBundle (R C : Type*) [CommRing R] [IsLocalRing R]
    [HenselianLocalRing R] [CommRing C] [Algebra R C] where
  /-- The henselian factor decomposition. -/
  decomp : HenselianFiniteAlgebraDecomposition.{_, _, uSDB} R C
  /-- Its factor functoriality. -/
  funct : HenselianFactorFunctoriality decomp
  /-- Its normal-factor package. -/
  normal : NormalLocalFactorPackage decomp

include hdomR hicR

/-- **Combined canonical stage bundle (Prompt 2, §6).**  By cases on `i = 0`: the
zero singleton decomposition data at stage `0` (whose unique local factor is `R`,
via `canonicalStageZeroWholeEquiv`), the supplied positive data otherwise. -/
noncomputable def canonicalStageBundle :
    ∀ i, StageDecompBundle R (CanonicalRawCompletedStage T p R i)
  | 0 =>
    { decomp := singletonHenselianDecomposition (R := R)
        (C := CanonicalRawCompletedStage T p R 0)
        (canonicalStageZeroWholeEquiv T Dquot p R)
      funct := singletonHenselianFactorFunctoriality (R := R)
        (C := CanonicalRawCompletedStage T p R 0)
        (canonicalStageZeroWholeEquiv T Dquot p R)
      normal := singletonNormalLocalFactorPackage (R := R)
        (C := CanonicalRawCompletedStage T p R 0)
        (canonicalStageZeroWholeEquiv T Dquot p R) }
  | (k + 1) =>
    { decomp := posData.decomposition (k + 1) (Nat.succ_pos k)
      funct := posData.functoriality (k + 1) (Nat.succ_pos k)
      normal := posData.normalFactors (k + 1) (Nat.succ_pos k) }

/-- **Combined canonical stage decomposition (Prompt 2, §6). -/
noncomputable def canonicalStageDecomposition (i : ℕ) :
    HenselianFiniteAlgebraDecomposition R (CanonicalRawCompletedStage T p R i) :=
  (canonicalStageBundle T Dquot p R posData i).decomp

/-- **Combined canonical stage factor functoriality (Prompt 2, §6). -/
noncomputable def canonicalStageFunctoriality (i : ℕ) :
    HenselianFactorFunctoriality (canonicalStageDecomposition T Dquot p R posData i) :=
  (canonicalStageBundle T Dquot p R posData i).funct

/-- **Combined canonical stage normal-factor package (Prompt 2, §6). -/
noncomputable def canonicalStageNormalFactors (i : ℕ) :
    NormalLocalFactorPackage (canonicalStageDecomposition T Dquot p R posData i) :=
  (canonicalStageBundle T Dquot p R posData i).normal

@[simp] theorem canonicalStageDecomposition_zero :
    canonicalStageDecomposition T Dquot p R posData 0
      = singletonHenselianDecomposition (canonicalStageZeroWholeEquiv T Dquot p R) := rfl

theorem canonicalStageDecomposition_pos (i : ℕ) (hi : 0 < i) :
    canonicalStageDecomposition T Dquot p R posData i
      = posData.decomposition i hi := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rfl

/-- **Zero-stage selected-factor equivalence (Prompt 2, §4).**  Every `PUnit`
factor of the zero singleton decomposition is definitionally `R`, so the
section-selected factor is `R` regardless of the chosen index. -/
noncomputable def canonicalZeroSelectedFactorEquiv {V : Type*} [CommRing V]
    [Algebra R V] [IsLocalRing V]
    (sec : CanonicalRawCompletedStage T p R 0 →ₐ[R] V) :
    letI P := singletonHenselianDecomposition (R := R)
      (C := CanonicalRawCompletedStage T p R 0) (canonicalStageZeroWholeEquiv T Dquot p R)
    letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
    letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
    SelectedCompletedFactor
        (P := singletonHenselianDecomposition (R := R)
          (C := CanonicalRawCompletedStage T p R 0)
          (canonicalStageZeroWholeEquiv T Dquot p R)) sec
      ≃ₐ[R] R := by
  letI P := singletonHenselianDecomposition (R := R)
    (C := CanonicalRawCompletedStage T p R 0) (canonicalStageZeroWholeEquiv T Dquot p R)
  letI := P.factor_commRing (selectedFactorIndex (P := P) sec)
  letI := P.factor_algebra (selectedFactorIndex (P := P) sec)
  exact AlgEquiv.refl

end Combine

end VasiuICM.Conditional

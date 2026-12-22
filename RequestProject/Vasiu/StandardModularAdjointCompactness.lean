import RequestProject.Vasiu.GL2AdjointIntegralLevel
import RequestProject.Vasiu.StandardModularGL2PAdicCompactness
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# Compact-open standard modular adjoint levels

This module constructs the standard integral levels of the represented
adjoint group as the inverse images of integral `GL₃` under its closed adjoint
embedding.  It treats `Q_p`, the full finite adèles, and the finite adèles
away from `p` uniformly through `GL2AdjointIntegralLevel`.

For each coefficient ring it proves compact openness and verifies that the
standard integral `GL₂` cover level maps into the adjoint level under
`GL₂ → PGL₂`.
-/

open scoped RestrictedProduct
open IsDedekindDomain

namespace VasiuICM
namespace StandardModularAdjointCompactness

set_option linter.unusedSectionVars false
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable local instance gl3Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

/-! ## The p-adic adjoint level -/

namespace PAdic

variable (p : ℕ) [Fact p.Prime]

noncomputable def integralRingHom : ℤ_[p] →+* ℚ_[p] :=
  GeneralLinearTwoPAdicCompactness.integralRingHom p

theorem integralRingHom_injective :
    Function.Injective (integralRingHom p) :=
  GeneralLinearTwoPAdicCompactness.integralRingHom_injective p

theorem integralRingHom_continuous : Continuous (integralRingHom p) :=
  continuous_subtype_val

theorem integralRingHom_range :
    Set.range (integralRingHom p) = rationalPadicIntegralSet p := by
  ext x
  simpa [integralRingHom] using!
    (GeneralLinearTwoPAdicCompactness.mem_integralSet_iff_range p x).symm

theorem integralRingHom_range_isOpen :
    IsOpen (Set.range (integralRingHom p)) := by
  rw [integralRingHom_range]
  exact rationalPadicIntegralSet_isOpen p

noncomputable def level :
    PAdicLevel p (Fact.out) ModularCurveShimura.adjointGroup :=
  ⟨GL2AdjointIntegralLevel.adjointIntegralSubgroup (integralRingHom p)⟩

theorem cover_subgroup_eq_generic :
    (fixedCoverPAdicLevel p (Fact.out)).subgroup =
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 2) (integralRingHom p) := by
  rw [GeneralLinearTwoPAdicCompactness.fixedCoverPAdicLevel_subgroup_eq_integralLevel]
  ext g
  change GeneralLinearTwoPAdicCompactness.matrixIntegral p
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) ↔
    GeneralLinearIntegralCompactness.matrixIntegral (integralRingHom p)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g)
  constructor
  · intro hg
    constructor
    · intro i j
      change _ ∈ Set.range (integralRingHom p)
      rw [integralRingHom_range]
      exact hg.1 i j
    · intro i j
      change _ ∈ Set.range (integralRingHom p)
      rw [integralRingHom_range]
      exact hg.2 i j
  · intro hg
    constructor
    · intro i j
      rw [← integralRingHom_range]
      exact hg.1 i j
    · intro i j
      rw [← integralRingHom_range]
      exact hg.2 i j

theorem level_isCompactOpen : (level p).IsCompactOpen := by
  simpa [level] using!
    GL2AdjointIntegralLevel.adjointIntegralSubgroup_isCompactOpen
      (integralRingHom p) (integralRingHom_injective p)
      (integralRingHom_continuous p) (integralRingHom_range_isOpen p)

theorem cover_mapsTo_level :
    (fixedCoverPAdicLevel p (Fact.out)).MapsTo
      (level p) GL2Adjoint.adjointQuotient := by
  rw [PAdicLevel.MapsTo, cover_subgroup_eq_generic]
  exact GL2AdjointIntegralLevel.coverIntegralSubgroup_mapsTo_adjoint
    (integralRingHom p)

end PAdic

/-! ## The full finite-adelic adjoint level -/

namespace FiniteAdele

noncomputable local instance coefficientRingT1 :
    T1Space RationalFiniteAdeleRing :=
  inferInstanceAs <| T1Space <|
    Πʳ v : HeightOneSpectrum ℤ,
      [v.adicCompletion ℚ, v.adicCompletionIntegers ℚ]

noncomputable local instance localContinuousAdd
    (v : HeightOneSpectrum ℤ) :
    ContinuousAdd (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : HeightOneSpectrum ℤ) :
    ContinuousMul (v.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localIsTopologicalRing
    (v : HeightOneSpectrum ℤ) :
    IsTopologicalRing (v.adicCompletionIntegers ℚ) :=
  IsTopologicalSemiring.toIsTopologicalRing ⟨⟩

noncomputable def integralRingHom :
    RationalFiniteAdeleIntegralProduct →+* RationalFiniteAdeleRing :=
  GeneralLinearTwoFiniteAdeleCompactness.integralRingHom

theorem integralRingHom_injective :
    Function.Injective integralRingHom :=
  GeneralLinearTwoFiniteAdeleCompactness.integralRingHom_injective

theorem integralRingHom_continuous : Continuous integralRingHom :=
  rationalFiniteAdeleIntegralMap_isOpenEmbedding.continuous

theorem integralRingHom_range_isOpen :
    IsOpen (Set.range integralRingHom) := by
  change IsOpen (Set.range rationalFiniteAdeleIntegralMap)
  exact rationalFiniteAdeleIntegralMap_isOpenEmbedding.isOpen_range

noncomputable def level :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  ⟨GL2AdjointIntegralLevel.adjointIntegralSubgroup integralRingHom⟩

theorem cover_subgroup_eq_generic :
    standardModularCoverFiniteAdelicLevel.subgroup =
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 2) integralRingHom := by
  ext g
  change generalLinearTwoMatrixIntegral
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) ↔
    GeneralLinearIntegralCompactness.matrixIntegral integralRingHom
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g)
  rfl

theorem level_isCompactOpen : level.IsCompactOpen := by
  simpa [level] using!
    GL2AdjointIntegralLevel.adjointIntegralSubgroup_isCompactOpen
      integralRingHom integralRingHom_injective integralRingHom_continuous
      integralRingHom_range_isOpen

theorem cover_mapsTo_level :
    standardModularCoverFiniteAdelicLevel.MapsTo
      level GL2Adjoint.adjointQuotient := by
  rw [FiniteAdelicLevel.MapsTo, cover_subgroup_eq_generic]
  exact GL2AdjointIntegralLevel.coverIntegralSubgroup_mapsTo_adjoint
    integralRingHom

end FiniteAdele

/-! ## The away-from-p adjoint level -/

namespace AwayFromP

variable (p : ℕ) (hp : p.Prime)

noncomputable local instance coefficientRingT1 :
    T1Space (RationalAwayFromPAdeleRing p hp) :=
  inferInstanceAs <| T1Space <|
    Πʳ v : RationalAwayFromPPlaces p,
      [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ]

noncomputable local instance localContinuousAdd
    (v : RationalAwayFromPPlaces p) :
    ContinuousAdd (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localContinuousMul
    (v : RationalAwayFromPPlaces p) :
    ContinuousMul (v.1.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

noncomputable local instance localIsTopologicalRing
    (v : RationalAwayFromPPlaces p) :
    IsTopologicalRing (v.1.adicCompletionIntegers ℚ) :=
  IsTopologicalSemiring.toIsTopologicalRing ⟨⟩

noncomputable def integralRingHom :
    RationalAwayFromPIntegralProduct p →+*
      RationalAwayFromPAdeleRing p hp :=
  GeneralLinearTwoAwayFromPCompactness.integralRingHom
    (ell := p) (hell := hp)

theorem integralRingHom_injective :
    Function.Injective (integralRingHom p hp) :=
  GeneralLinearTwoAwayFromPCompactness.integralRingHom_injective
    (ell := p) (hell := hp)

theorem integralRingHom_continuous :
    Continuous (integralRingHom p hp) :=
  (rationalAwayFromPIntegralMap_isOpenEmbedding p hp).continuous

theorem integralRingHom_range_isOpen :
    IsOpen (Set.range (integralRingHom p hp)) := by
  change IsOpen (Set.range (rationalAwayFromPIntegralMap p hp))
  exact (rationalAwayFromPIntegralMap_isOpenEmbedding p hp).isOpen_range

noncomputable def level :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  ⟨GL2AdjointIntegralLevel.adjointIntegralSubgroup
    (integralRingHom p hp)⟩

theorem cover_subgroup_eq_generic :
    (standardModularCoverAwayFromPIntegralLevel p hp).subgroup =
      GeneralLinearIntegralCompactness.pointIntegralSubgroup
        (n := Fin 2) (integralRingHom p hp) := by
  ext g
  change generalLinearTwoAwayFromPMatrixIntegral (q := p) (hq := hp)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) ↔
    GeneralLinearIntegralCompactness.matrixIntegral (integralRingHom p hp)
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g)
  rfl

theorem level_isCompactOpen : (level p hp).IsCompactOpen := by
  simpa [level] using!
    GL2AdjointIntegralLevel.adjointIntegralSubgroup_isCompactOpen
      (integralRingHom p hp) (integralRingHom_injective p hp)
      (integralRingHom_continuous p hp) (integralRingHom_range_isOpen p hp)

theorem cover_mapsTo_level :
    (standardModularCoverAwayFromPIntegralLevel p hp).MapsTo
      (level p hp) GL2Adjoint.adjointQuotient := by
  rw [AwayFromPLevel.MapsTo, cover_subgroup_eq_generic]
  exact GL2AdjointIntegralLevel.coverIntegralSubgroup_mapsTo_adjoint
    (integralRingHom p hp)

end AwayFromP
end StandardModularAdjointCompactness
end VasiuICM

#print axioms VasiuICM.StandardModularAdjointCompactness.PAdic.level_isCompactOpen

#print axioms VasiuICM.StandardModularAdjointCompactness.PAdic.cover_mapsTo_level

#print axioms VasiuICM.StandardModularAdjointCompactness.FiniteAdele.level_isCompactOpen

#print axioms VasiuICM.StandardModularAdjointCompactness.FiniteAdele.cover_mapsTo_level

#print axioms VasiuICM.StandardModularAdjointCompactness.AwayFromP.level_isCompactOpen

#print axioms VasiuICM.StandardModularAdjointCompactness.AwayFromP.cover_mapsTo_level

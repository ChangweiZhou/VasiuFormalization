import RequestProject.Vasiu.OriginalActualStageTensorComparison
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-! Noetherianity and finite principal covers on the literal original finite stages.
No assertion about Noetherianity or quasi-compactness of arbitrary opens of the
full inverse limit is used. The coefficient presentation, not smoothness, gives
Noetherianity, so no unit-of-three premise is needed here. -/
set_option autoImplicit false
noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R] [IsNoetherianRing R]

theorem originalCoefficient_noetherian_for_stage :
    IsNoetherianRing (CoordinateRing R) := by
  letI : IsNoetherianRing (PolynomialRing R) := by
    change IsNoetherianRing (MvPolynomial (Fin 2) R)
    infer_instance
  letI : IsNoetherianRing (AffineRing R) := by
    change IsNoetherianRing (PolynomialRing R ⧸ levelIdeal R)
    infer_instance
  change IsNoetherianRing (Localization.Away (denominatorBase R))
  infer_instance

theorem actualStageRing_noetherian (i : ThreeDivisibleUnitDrinfeldLevel R) :
    IsNoetherianRing (actualStageRing R i) := by
  letI : IsNoetherianRing (CoordinateRing R) :=
    originalCoefficient_noetherian_for_stage R
  change IsNoetherianRing
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier
  exact IsNoetherianRing.of_finite (CoordinateRing R)
    (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier

/-- Every open of an actual finite stage has a finite set of principal generators. -/
theorem actualStageOpen_finite_principal_generators
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (V : TopologicalSpace.Opens (PrimeSpectrum (actualStageRing R i))) :
    ∃ s : Finset (actualStageRing R i),
      (PrimeSpectrum.zeroLocus (s : Set (actualStageRing R i)))ᶜ =
        (V : Set (PrimeSpectrum (actualStageRing R i))) := by
  letI : IsNoetherianRing (actualStageRing R i) := actualStageRing_noetherian R i
  exact PrimeSpectrum.isCompact_isOpen_iff.mp
    ⟨TopologicalSpace.NoetherianSpace.isCompact _, V.isOpen⟩

/-- Pointwise finite-principal-cover form; each selected basic open lies in V. -/
theorem actualStageOpen_finite_principal_cover
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (V : TopologicalSpace.Opens (PrimeSpectrum (actualStageRing R i))) :
    ∃ s : Finset (actualStageRing R i), ∀ x : PrimeSpectrum (actualStageRing R i),
      x ∈ V ↔ ∃ f ∈ s, x ∈ PrimeSpectrum.basicOpen f := by
  obtain ⟨s, hs⟩ := actualStageOpen_finite_principal_generators R i V
  refine ⟨s, fun x => ?_⟩
  change x ∈ (V : Set (PrimeSpectrum (actualStageRing R i))) ↔ _
  rw [← hs]
  simp only [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus, Set.not_subset,
    Finset.mem_coe, PrimeSpectrum.mem_basicOpen, SetLike.mem_coe]

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageRing_noetherian
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageOpen_finite_principal_generators
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.actualStageOpen_finite_principal_cover

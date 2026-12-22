import RequestProject.Vasiu.UniversalThreePowerBasisIdealIso

/-! Finite étaleness of the SAME selected coefficient algebra, transported
through the proved section-preserving native basis-cut isomorphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

theorem threePowerBasisAlgebra_finiteEtale (r : ℕ) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
      (threePowerBasisAlgebra R r).carrier))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
      (threePowerBasisAlgebra R r).carrier))) := by
  letI : IsFinite (threePowerBasisIdealBase R r) :=
    (threePowerBasisIdeal_finiteEtale R r).1
  letI : Etale (threePowerBasisIdealBase R r) :=
    (threePowerBasisIdeal_finiteEtale R r).2
  rw [← threePowerBasisAlgebraIsoIdeal_over R r]
  exact ⟨inferInstance,inferInstance⟩

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisAlgebra_finiteEtale

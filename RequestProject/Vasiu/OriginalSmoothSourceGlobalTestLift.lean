import RequestProject.Vasiu.OriginalTestLocalLiftFaithfullyFlatDescent
import RequestProject.Vasiu.OriginalSmoothSourceEtaleLocalCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original test maps lift globally: the étale faithfully flat local cover,
local smooth-source lift, actual difference/cocycle, Hom correction, and final
faithfully flat descent are all produced. No local cover, map, or cocycle is
supplied and no algebra structure B→C is introduced. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (R B A C : Type u) [CommRing R] [CommRing B] [CommRing A] [CommRing C]
  [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
  [Algebra R C] [Algebra.FinitePresentation R B]
  [Algebra.Etale B A] [Module.FaithfullyFlat B A] [Algebra.Smooth R A]

include A in
theorem originalSmoothSource_exists_global_test_lift
    (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I) :
    ∃ F : B →ₐ[R] C, (Ideal.Quotient.mkₐ R I).comp F = φ := by
  classical
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  obtain ⟨s,Q,h⟩ := originalSmoothSource_exists_etale_faithful_local_cover R B A C I hI φ
  let S := ∀ x : s, (Q x).Ring
  letI : Algebra R S := ((algebraMap C S).comp (algebraMap R C)).toAlgebra
  letI : IsScalarTower R C S := IsScalarTower.of_algebraMap_eq fun r => rfl
  obtain ⟨het,hff,f,hf⟩ := h
  letI : Module.FaithfullyFlat C S := hff
  apply exists_globalLift_of_original_localLift R B C S I hI φ f
  ext b
  exact hf b

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalSmoothSource_exists_global_test_lift

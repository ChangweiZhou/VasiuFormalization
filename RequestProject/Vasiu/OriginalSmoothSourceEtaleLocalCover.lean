import RequestProject.Vasiu.LiftedEtaleCoverReductionMap
import RequestProject.Vasiu.OriginalSmoothSourceLocalLift

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original smooth source supplies a genuine local lift over a PRODUCED
étale faithfully flat cover of the thickened test ring. Its actual test pullback
is used only as the reduced étale cover. No map B→C is assumed. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B A C : Type u)
variable [CommRing R] [CommRing B] [CommRing A] [CommRing C]
variable [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
variable [Algebra R C] [Algebra.Smooth R A]
variable [Algebra.Etale B A] [Module.FaithfullyFlat B A]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)


include hI in
 theorem originalSmoothSource_exists_etale_faithful_local_cover :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    ∃ s : Finset ((C ⧸ I) ⊗[B] A), ∃ Q : s → StandardEtalePair C,
      let S := ∀ x : s, (Q x).Ring
      letI : Algebra R S := ((algebraMap C S).comp (algebraMap R C)).toAlgebra
      Algebra.Etale C S ∧ Module.FaithfullyFlat C S ∧
      ∃ f : B →ₐ[R] S, ∀ b : B,
        Ideal.Quotient.mk (I.map (algebraMap C S)) (f b) =
          @algebraMap (C ⧸ I) (S ⧸ I.map (algebraMap C S)) _ _
            (idealReducedBaseAlgebra C S I) (φ b) := by
  classical
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  obtain ⟨s,Q,e,het,hff⟩ := exists_lifted_etale_faithful_cover C I hI ((C ⧸ I) ⊗[B] A)
  refine ⟨s,Q,?_⟩
  let S := ∀ x : s, (Q x).Ring
  letI : Algebra R S := ((algebraMap C S).comp (algebraMap R C)).toAlgebra
  letI : IsScalarTower R C S := IsScalarTower.of_algebraMap_eq fun r => rfl
  let ψ := liftedCoverReductionMap C I ((C ⧸ I) ⊗[B] A) s Q e
  obtain ⟨f,hf⟩ := originalSmoothSource_exists_local_lift R B A C S I hI φ ψ
  exact ⟨het,hff,f,hf⟩

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalSmoothSource_exists_etale_faithful_local_cover

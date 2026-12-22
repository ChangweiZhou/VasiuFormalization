import RequestProject.Vasiu.IdealQuotientBaseChangePushout
import Mathlib.RingTheory.Smooth.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A map from the actual test pullback of the ORIGINAL smooth algebra gives a
local lift. The test pullback is not assumed smooth over the original ground,
and no algebra structure B→C is introduced. Cover existence is handled separately. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B A C S : Type u)
variable [CommRing R] [CommRing B] [CommRing A] [CommRing C] [CommRing S]
variable [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
variable [Algebra R C] [Algebra C S] [Algebra R S] [IsScalarTower R C S]
variable [Algebra.Smooth R A]
variable (I : Ideal C) (hI : I ^ 2 = ⊥) (φ : B →ₐ[R] C ⧸ I)

local instance localLiftReducedAlgebra : Algebra (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
  idealReducedBaseAlgebra C S I

include hI in
 theorem originalSmoothSource_exists_local_lift :
    letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
    ∀ ψ : (C ⧸ I) ⊗[B] A →ₐ[C ⧸ I] S ⧸ I.map (algebraMap C S),
    ∃ f : B →ₐ[R] S, ∀ b : B,
      Ideal.Quotient.mk (I.map (algebraMap C S)) (f b) =
        algebraMap (C ⧸ I) (S ⧸ I.map (algebraMap C S)) (φ b) := by
  letI : Algebra B (C ⧸ I) := φ.toRingHom.toAlgebra
  intro ψ
  letI : IsScalarTower R B (C ⧸ I) := IsScalarTower.of_algHom φ
  letI : IsScalarTower R (C ⧸ I) (S ⧸ I.map (algebraMap C S)) :=
    IsScalarTower.of_algebraMap_eq fun r => by
      rw [IsScalarTower.algebraMap_apply R C (S ⧸ I.map (algebraMap C S)),
        IsScalarTower.algebraMap_apply R C (C ⧸ I),
        ← IsScalarTower.algebraMap_apply C (C ⧸ I) (S ⧸ I.map (algebraMap C S))]
  let fbar : A →ₐ[R] S ⧸ I.map (algebraMap C S) :=
    (ψ.restrictScalars R).comp
      ((Algebra.TensorProduct.includeRight : A →ₐ[B] (C ⧸ I) ⊗[B] A).restrictScalars R)
  have hnil : IsNilpotent (I.map (algebraMap C S)) :=
    ⟨2,extendedIdeal_squareZero C S I hI⟩
  let fA : A →ₐ[R] S := Algebra.FormallySmooth.lift _ hnil fbar
  refine ⟨fA.comp (IsScalarTower.toAlgHom R B A),?_⟩
  intro b
  change Ideal.Quotient.mk (I.map (algebraMap C S)) (fA (algebraMap B A b)) = _
  rw [Algebra.FormallySmooth.mk_lift]
  change ψ ((Algebra.TensorProduct.includeRight : A →ₐ[B] (C ⧸ I) ⊗[B] A)
    (algebraMap B A b)) = _
  rw [AlgHom.commutes,IsScalarTower.algebraMap_apply B (C ⧸ I) ((C ⧸ I) ⊗[B] A),
    ψ.commutes]
  rfl

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.originalSmoothSource_exists_local_lift

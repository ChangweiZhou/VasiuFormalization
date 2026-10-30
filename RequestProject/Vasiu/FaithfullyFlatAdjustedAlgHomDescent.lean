import RequestProject.Verified.FaithfullyFlatAmitsur
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Descent of an actually constructed adjusted algebra map along the native
faithfully flat equalizer. No algebra structure B→C is introduced. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B C S : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R S] [Algebra C S]
  [IsScalarTower R C S] [Module.FaithfullyFlat C S]

theorem existsUnique_adjustedAlgHom_descent (f : B →ₐ[R] S)
    (hc : ∀ b, f b ⊗ₜ[C] (1 : S) = 1 ⊗ₜ[C] f b) :
    ∃! F : B →ₐ[R] C, (IsScalarTower.toAlgHom R C S).comp F = f := by
  obtain ⟨β, hβ, huniq⟩ :=
    FaithfullyFlatAmitsur.existsUnique_ringHom_lift f.toRingHom hc
  have hval (b : B) : algebraMap C S (β b) = f b :=
    congrArg (fun k : B →+* S => k b) hβ
  let F : B →ₐ[R] C :=
    { β with
      commutes' := by
        intro r
        apply FaithfulSMul.algebraMap_injective C S
        exact (hval (algebraMap R B r)).trans
          ((f.commutes r).trans (IsScalarTower.algebraMap_apply R C S r)) }
  have hF : (IsScalarTower.toAlgHom R C S).comp F = f := by
    ext b
    exact hval b
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  ext b
  apply FaithfulSMul.algebraMap_injective C S
  exact (congrArg (fun k : B →ₐ[R] S => k b) hF').trans (hval b).symm

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.existsUnique_adjustedAlgHom_descent

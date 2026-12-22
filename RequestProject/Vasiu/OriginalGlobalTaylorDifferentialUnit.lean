import RequestProject.Vasiu.OriginalGlobalStalkDifferentialFrame
import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The Taylor differential factor of the SAME supplied global frame is a unit.
No stalk frame or unit factor is assumed. The actual augmentation and parameter
remain supplied data, to be instantiated by the checked original producers. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

 theorem originalGlobalTaylorDifferential_isUnit
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (ω : Γ(f.kaehler,⊤)) (hω : Scheme.Modules.IsFrameOn ω ⊤)
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
    ∀ (σ : X.presheaf.stalk x →ₐ[K] K) (t : X.presheaf.stalk x)
      (ht : t ∈ nonZeroDivisors (X.presheaf.stalk x))
      (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
    IsUnit (principalAugmentationTaylorDifferential σ ht hI
      (originalGlobalStalkDifferential f ω U hU x hx)) := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ f)).hom.toAlgebra
  intro σ t ht hI
  obtain ⟨E,hE⟩ := originalGlobalStalkDifferential_frame f ω hω U hU x hx
  rw [← hE]
  exact principalAugmentationTaylorDifferential_frame_isUnit σ ht hI E
end VasiuICM
#print axioms VasiuICM.originalGlobalTaylorDifferential_isUnit

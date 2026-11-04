import RequestProject.Reuse.IdealNormalTargetRepresentation

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A) (σ : A →+* A) (l t : Type*)
  (N : Type*) [AddCommGroup N] [Module A N]
local notation "P" => ((l → A) × (t → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)

/-- Genuine divided/Frobenius commutation implies representation compatibility. This
forward direction needs neither a generator, an ideal-action axiom, nor generation. -/
theorem idealNormalMorphism_representation_of_laws
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P)
    (Q2 : Submodule A N) (D2 : Q2 →ₛₗ[σ] N) (F2 : N →ₛₗ[σ] N)
    (f : P →ₗ[A] N) (fq : Q →ₗ[A] Q2)
    (hD : f.comp D = D2.comp fq) (hF : f.comp F = F2.comp f) :
    f.comp (idealNormalGivenRepresentation A I σ l t D F) =
      idealNormalTargetRepresentation A I σ l t N (D2.comp fq) (F2.comp f) := by
  apply LinearMap.ext
  intro v
  have hd := congrArg (fun m : Q →ₛₗ[σ] N => m (idealNormalLeftLift A I l t v)) hD
  have hf := congrArg (fun m : P →ₛₗ[σ] N => m (idealNormalRightProjection A l t v)) hF
  change f (D (idealNormalLeftLift A I l t v) + F (idealNormalRightProjection A l t v)) =
    D2 (fq (idealNormalLeftLift A I l t v)) + F2 (f (idealNormalRightProjection A l t v))
  exact (map_add f _ _).trans (congrArg₂ (fun aa bb : N => aa + bb) hd hf)
end VasiuICM

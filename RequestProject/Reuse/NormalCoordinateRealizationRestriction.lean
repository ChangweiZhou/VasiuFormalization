import RequestProject.Reuse.NormalCoordinateOperatorRealization
import RequestProject.Reuse.IdealNormalIdealEnlargement

noncomputable section
namespace VasiuICM
variable (A P : Type*) [CommRing A] [AddCommGroup P] [Module A P]
  (H I : Ideal A) (hHI : H ≤ I) (l t : Type*)
  (QH QI : Submodule A P) (hinc : QH ≤ QI)
  (e : ((l → A) × (t → A)) ≃ₗ[A] P)
  (hcH : QH.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A H l t))
  (hcI : QI.comap e.toLinearMap = LinearMap.range (idealNormalInclusion A I l t))

theorem normalCoordinateSubmoduleEquiv_inclusion
    (q : LinearMap.range (idealNormalInclusion A H l t)) :
    normalCoordinateSubmoduleEquiv A P I l t QI e hcI
      (idealNormalIdealInclusion A H I hHI l t q) =
    Submodule.inclusion hinc (normalCoordinateSubmoduleEquiv A P H l t QH e hcH q) := by
  apply Subtype.ext
  rfl

theorem normalCoordinateDividedRealization_restriction (σ : A →+* A)
    (D0H : LinearMap.range (idealNormalInclusion A H l t) →ₛₗ[σ] ((l → A) × (t → A)))
    (D0I : LinearMap.range (idealNormalInclusion A I l t) →ₛₗ[σ] ((l → A) × (t → A)))
    (DH : QH →ₛₗ[σ] P)
    (hres : ∀ q, D0I (idealNormalIdealInclusion A H I hHI l t q) = D0H q)
    (hDH : ∀ q, e (D0H q) = DH (normalCoordinateSubmoduleEquiv A P H l t QH e hcH q))
    (q : QH) :
    normalCoordinateDividedRealization A P I l t QI e hcI σ D0I
      (Submodule.inclusion hinc q) = DH q := by
  obtain ⟨q0,rfl⟩ := (normalCoordinateSubmoduleEquiv A P H l t QH e hcH).surjective q
  rw [← normalCoordinateSubmoduleEquiv_inclusion A P H I hHI l t QH QI hinc e hcH hcI,
    normalCoordinateDividedRealization_readback, hres, hDH]
end VasiuICM

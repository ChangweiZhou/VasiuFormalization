import RequestProject.Vasiu.PrincipalMapCertificatesCover
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Literal localization certificates and the actual source unit ideal let
standard-smooth pieces prove relative dimension for the source chart.
There is no assertion that the whole chart is standard smooth. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem principalMapCertificates_locally_standardSmooth_relativeDimension
    (n : ℕ) {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
    {ι : Type v} (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra D (C i)]
    (φ : ∀ i, B →ₐ[D] C i) (b : ι → B)
    (hc : Ideal.span (Set.range b) = ⊤)
    (hp : ∀ i, PrincipalMapCertificate (φ i).toRingHom (b i))
    (hs : ∀ i, Algebra.IsStandardSmoothOfRelativeDimension n D (C i)) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap D B) := by
  letI : ∀ i, Algebra B (C i) := fun i => (φ i).toRingHom.toAlgebra
  letI : ∀ i, IsLocalization.Away (b i) (C i) := fun i => (hp i).2.1
  apply RingHom.locally_of_exists
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n))
    (algebraMap D B) b hc C
  intro i
  change RingHom.IsStandardSmoothOfRelativeDimension n
    ((φ i).toRingHom.comp (algebraMap D B))
  have heq : (φ i).toRingHom.comp (algebraMap D B) = algebraMap D (C i) := by
    apply RingHom.ext
    intro d
    exact (φ i).commutes d
  rw [heq]
  exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr (hs i)

theorem principalMapCertificates_smooth_relativeDimension
    (n : ℕ) {D B : Type u} [CommRing D] [CommRing B] [Algebra D B]
    {ι : Type v} (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra D (C i)]
    (φ : ∀ i, B →ₐ[D] C i) (b : ι → B)
    (hc : Ideal.span (Set.range b) = ⊤)
    (hp : ∀ i, PrincipalMapCertificate (φ i).toRingHom (b i))
    (hs : ∀ i, Algebra.IsStandardSmoothOfRelativeDimension n D (C i)) :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom (algebraMap D B))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  exact principalMapCertificates_locally_standardSmooth_relativeDimension n C φ b hc hp hs

end VasiuICM
#print axioms VasiuICM.principalMapCertificates_locally_standardSmooth_relativeDimension
#print axioms VasiuICM.principalMapCertificates_smooth_relativeDimension

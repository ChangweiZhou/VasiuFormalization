import RequestProject.Vasiu.OriginalDivisorGlobalMultiplication
import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.Algebra.BigOperators.Fin

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v w z
open CategoryTheory AlgebraicGeometry
open scoped BigOperators
namespace VasiuICM

private theorem bilinear_coordinates_of_regular_unit
    {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M]
    {N : Type w} [AddCommGroup N] [Module R N]
    {P : Type z} [AddCommGroup P] [Module R P]
    (eM : R ≃ₗ[R] M) (eN : R ≃ₗ[R] N) (eP : R ≃ₗ[R] P)
    (t u : R) (ht : t ∈ nonZeroDivisors R) (hu : u ∈ nonZeroDivisors R)
    (F : M →ₗ[R] N →ₗ[R] P)
    (hF : F (t • eM 1) (u • eN 1) = eP (t*u)) (s : M) (z : N) :
    eP.symm (F s z) = eM.symm s * eN.symm z := by
  let G : M →ₗ[R] N →ₗ[R] P :=
    ((LinearMap.mul R R).compl₁₂ eM.symm.toLinearMap eN.symm.toLinearMap).compr₂ eP.toLinearMap
  have hG : G (t • eM 1) (u • eN 1) = eP (t*u) := by
    change eP (eM.symm (t • eM 1) * eN.symm (u • eN 1)) = _
    simp only [map_smul,LinearEquiv.symm_apply_apply,smul_eq_mul,mul_one]
  have he := bilinearMap_eq_of_regular_frame_value eM eN eP t u ht hu F G (hF.trans hG.symm)
  rw [he]
  change eP.symm (eP (eM.symm s * eN.symm z)) = _
  exact eP.symm_apply_apply _

namespace AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- The actual global product has literal multiplicative coordinates in ANY
same-equation normalized source/target frames, regardless of chosen gluing charts. -/
theorem identityDivisor_product_frameCoordinates
    (m n : ℕ) (U : A.carrier.Opens) (t : Γ(A.carrier,U))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,U))
    (ξ : Γ(A.identityDivisorModule m,U)) (hξ : IsFrameOn ξ U)
    (ζ : Γ(A.identityDivisorModule n,U)) (hζ : IsFrameOn ζ U)
    (ω : Γ(A.identityDivisorModule (m+n),U)) (hω : IsFrameOn ω U)
    (hm : Hom.app (A.unitToIdentityDivisor m) U (1 : Γ(A.carrier,U)) = (t^m) • ξ)
    (hn : Hom.app (A.unitToIdentityDivisor n) U (1 : Γ(A.carrier,U)) = (t^n) • ζ)
    (hmn : Hom.app (A.unitToIdentityDivisor (m+n)) U (1 : Γ(A.carrier,U)) = (t^(m+n)) • ω)
    (s : Γ(A.identityDivisorModule m,U)) (z : Γ(A.identityDivisorModule n,U)) :
    (frameSelfEquiv ω hω).symm ((A.identityDivisorBilinearProduct m n).app U le_top s z) =
      (frameSelfEquiv ξ hξ).symm s * (frameSelfEquiv ζ hζ).symm z := by
  apply bilinear_coordinates_of_regular_unit (frameSelfEquiv ξ hξ)
    (frameSelfEquiv ζ hζ) (frameSelfEquiv ω hω) (t^m) (t^n)
    ((nonZeroDivisors Γ(A.carrier,U)).pow_mem ht m)
    ((nonZeroDivisors Γ(A.carrier,U)).pow_mem ht n)
  change (A.identityDivisorBilinearProduct m n).app U le_top
    ((t^m) • ((1 : Γ(A.carrier,U)) • ξ))
    ((t^n) • ((1 : Γ(A.carrier,U)) • ζ)) = ((t^m)*(t^n)) • ω
  simp only [one_smul]
  rw [← hm,← hn,A.identityDivisorBilinearProduct_unit,hmn,pow_add]

/-- Apply the ACTUAL identity-chart augmentation to the genuine frame
coefficients. The output uses the original base-chart ring Γ(S,V). -/
theorem identityDivisor_product_leadingCoefficient
    (m n : ℕ) (U : A.carrier.affineOpens) (V : S.affineOpens)
    (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (ξ : Γ(A.identityDivisorModule m,U.1)) (hξ : IsFrameOn ξ U.1)
    (ζ : Γ(A.identityDivisorModule n,U.1)) (hζ : IsFrameOn ζ U.1)
    (ω : Γ(A.identityDivisorModule (m+n),U.1)) (hω : IsFrameOn ω U.1)
    (hm : Hom.app (A.unitToIdentityDivisor m) U.1 (1 : Γ(A.carrier,U.1)) = (t^m) • ξ)
    (hn : Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1)) = (t^n) • ζ)
    (hmn : Hom.app (A.unitToIdentityDivisor (m+n)) U.1 (1 : Γ(A.carrier,U.1)) = (t^(m+n)) • ω)
    (s : Γ(A.identityDivisorModule m,U.1)) (z : Γ(A.identityDivisorModule n,U.1)) :
    IdentityChart.augmentationRingHom A.one U V hpre
      ((frameSelfEquiv ω hω).symm ((A.identityDivisorBilinearProduct m n).app U.1 le_top s z)) =
    IdentityChart.augmentationRingHom A.one U V hpre ((frameSelfEquiv ξ hξ).symm s) *
      IdentityChart.augmentationRingHom A.one U V hpre ((frameSelfEquiv ζ hζ).symm z) := by
  rw [A.identityDivisor_product_frameCoordinates m n U.1 t ht ξ hξ ζ hζ ω hω hm hn hmn,
    map_mul]

end AbelianSchemeCore

/-- Convention check for existing PP polynomial representatives: augmentation
kills t, so coefficient index ZERO (not n-1) is the leading-pole coefficient. -/
theorem augmentation_truncated_polynomial_constant
    {R C : Type u} [CommRing R] [CommRing C]
    (ρ : R →+* C) (ε : C →+* R) (hρ : ∀ a, ε (ρ a) = a)
    (t : C) (ht : ε t = 0) (n : ℕ) (a : Fin (n+1) → R) :
    ε (∑ i : Fin (n+1), ρ (a i) * t^(i : ℕ)) = a 0 := by
  simp [Fin.sum_univ_succ,map_sum,map_mul,map_pow,ht,hρ]

end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_product_leadingCoefficient
#print axioms VasiuICM.augmentation_truncated_polynomial_constant

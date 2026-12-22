import RequestProject.Vasiu.OriginalOffIdentityPolynomialGeneration
import RequestProject.Vasiu.OriginalBoundedPoleExtension
import RequestProject.Vasiu.LocalizedNormalizedLowPoleBases

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The complement carries the actual structural coefficient action. This
algebra is installed only on its function ring, never on native pushforwards. -/
abbrev identityComplementCoefficientAlgebra : Algebra Γ(S,⊤) Γ(A.carrier,A.identityComplement) :=
  (A.hom.appLE ⊤ A.identityComplement (by simp)).hom.toAlgebra

variable
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (hfil : HasNativeLeadingFiltration A U hpre ξ)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)

include U hpre t ht hI ξ hξ he hconst hfil hx hy in
/-- Every actual complement function lies in any subring containing structural
coefficients and the two normalized coordinates. No affineness is asserted. -/
theorem identityComplement_subring_eq_top
    (T : Subring Γ(A.carrier,A.identityComplement))
    (hscalar : ∀ a : Γ(S,⊤), (A.hom.appLE ⊤ A.identityComplement (by simp)).hom a ∈ T)
    (hxT : A.identityDivisorOffIdentityCoordinate 2 A.identityComplement
      (fun _ h => h) x ∈ T)
    (hyT : A.identityDivisorOffIdentityCoordinate 3 A.identityComplement
      (fun _ h => h) y ∈ T) : T = ⊤ := by
  apply top_unique
  intro s _
  obtain ⟨n,z,hz⟩ := A.identityComplement_exists_bounded_pole_extension U hpre t hI ξ hξ he s
  have hcoord : A.identityDivisorOffIdentityCoordinate n A.identityComplement
      (fun _ h => h) z = s := by
    unfold identityDivisorOffIdentityCoordinate
    rw [hz]
    apply (frameSelfEquiv _ _).injective
    rw [LinearEquiv.apply_symm_apply]
    change Hom.app (A.unitToIdentityDivisor n) A.identityComplement s =
      s • Hom.app (A.unitToIdentityDivisor n) A.identityComplement
        (1 : Γ(A.carrier,A.identityComplement))
    simpa only [smul_eq_mul,mul_one] using!
      (Hom.app_smul (A.unitToIdentityDivisor n) s
        (1 : Γ(A.carrier,A.identityComplement)))
  rw [← hcoord]
  exact A.identityDivisorOffIdentityCoordinate_mem_subring U hpre t ht hI ξ hξ he
    hconst hfil x y hx hy A.identityComplement (fun _ h => h) T hscalar hxT hyT n z

include U hpre t ht hI ξ hξ he hconst hfil hx hy in
/-- Genuine generation of the complement's function algebra by these exact
x,y coordinates; it does not identify the complement with its spectrum. -/
theorem identityComplement_adjoin_coordinates_eq_top :
    letI := A.identityComplementCoefficientAlgebra
    Algebra.adjoin Γ(S,⊤)
      ({A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x,
        A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y} :
        Set Γ(A.carrier,A.identityComplement)) = ⊤ := by
  letI := A.identityComplementCoefficientAlgebra
  let B := Algebra.adjoin Γ(S,⊤)
    ({A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x,
      A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y} :
      Set Γ(A.carrier,A.identityComplement))
  have hB : B.toSubring = ⊤ :=
    A.identityComplement_subring_eq_top U hpre t ht hI ξ hξ he hconst hfil x y hx hy
      B.toSubring (fun a => B.algebraMap_mem a)
      (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))
  apply top_unique
  intro s _
  change s ∈ B.toSubring
  rw [hB]
  trivial

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_subring_eq_top
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_adjoin_coordinates_eq_top

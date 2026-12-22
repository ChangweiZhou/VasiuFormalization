import RequestProject.Vasiu.IdentityPrincipalPartsSectionKernel
import RequestProject.Vasiu.IdentityDivisorNumerator

/-! Actual ideal inclusion is injective on every open (not only affine opens).
Equal principal parts imply paired numerators differ by the literal nth
parameter power. No equality of independently chosen divisor lifts is claimed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem toModulesι_app_injective_anyOpen {X : Scheme.{u}} (I : X.IdealSheafData)
    (O : X.Opens) : Function.Injective (Scheme.Modules.Hom.app I.toModulesι O) := by
  let e := (I.toModulesSectionsKernelIso O).toLinearEquiv
  have he (v : Γ(I.toModules,O)) :
      (e v).val = Scheme.Modules.Hom.app I.toModulesι O v := by
    exact ConcreteCategory.congr_hom (I.toModulesSectionsKernelIso_hom_subtype O) v
  intro a b hab
  apply e.injective
  apply Subtype.ext
  exact (he a).trans (hab.trans (he b).symm)

end AlgebraicGeometry.Scheme.IdealSheafData
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

theorem pairedNumerator_sub_eq_parameter_power
    (n : ℕ) (O : A.carrier.Opens) (c : Γ(A.carrier,O))
    (ξ : Γ((A.one.ker^n).toModules,O))
    (hξ : Scheme.Modules.Hom.app (A.one.ker^n).toModulesι O ξ = c^n)
    (a b : Γ(A.identityDivisorModule n,O))
    (hab : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) O a =
      Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) O b) :
    ∃ f : Γ(A.carrier,O),
      Scheme.Modules.localHomEval a ξ - Scheme.Modules.localHomEval b ξ = f * c^n := by
  have hz : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) O (a-b) = 0 := by
    rw [map_sub, hab, sub_self]
  obtain ⟨f,hf⟩ := A.identityPrincipalPartsProjection_section_kernel n O (a-b) hz
  have hunit : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O f =
      f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O)) := by
    simpa only [smul_eq_mul, mul_one] using!
      (Scheme.Modules.Hom.app_smul (A.unitToIdentityDivisor n) f (1 : Γ(A.carrier,O)))
  have he := congrArg (fun z : Γ(A.identityDivisorModule n,O) =>
    (show Γ(A.carrier,O) from Scheme.Modules.localHomEval z ξ)) hf
  dsimp only at he
  rw [hunit, Scheme.Modules.localHomEval_smul] at he
  change f * (show Γ(A.carrier,O) from Scheme.Modules.localHomEval
    (Scheme.Modules.Hom.app (Scheme.Modules.unitToLocalHom (A.one.ker^n).toModulesι)
      O (1 : Γ(A.carrier,O))) ξ) =
    Scheme.Modules.localHomEval a ξ - Scheme.Modules.localHomEval b ξ at he
  rw [Scheme.Modules.unitToLocalHom_app_one_eval, hξ] at he
  exact ⟨f,he.symm⟩

end VasiuICM.AbelianSchemeCore
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.toModulesι_app_injective_anyOpen
#print axioms VasiuICM.AbelianSchemeCore.pairedNumerator_sub_eq_parameter_power

import RequestProject.Vasiu.OriginalPrincipalPartsMayerVietoris
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame

/-! The original first-minus-second MV coefficient after restriction.
The right coefficient is produced from the actual off-identity unit map;
no local lift or overlap representative is changed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

theorem moduleHom_app_restrict {X : Scheme.{u}} {M N : X.Modules}
    (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (s : Γ(M,U)) :
    Scheme.Modules.Hom.app φ V (M.presheaf.map (homOfLE h).op s) =
      N.presheaf.map (homOfLE h).op (Scheme.Modules.Hom.app φ U s) :=
  ConcreteCategory.congr_hom ((Scheme.Modules.Hom.mapPresheaf φ).naturality (homOfLE h).op) s

theorem moduleRestriction_comp {X : Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V) (s : Γ(M,U)) :
    M.presheaf.map (homOfLE hWV).op (M.presheaf.map (homOfLE hVU).op s) =
      M.presheaf.map (homOfLE (hWV.trans hVU)).op s := by
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsMVWitness.offIdentity_difference
    (n : ℕ) (U V : A.carrier.Opens) (hcover : U ⊔ V = ⊤)
    (z : Γ(A.identityPrincipalPartsModule n,⊤))
    (w : A.PrincipalPartsMVWitness n U V hcover z)
    {O : A.carrier.Opens} (hO : O ≤ U ⊓ V)
    (hV : ∀ p ∈ V, p ∉ Set.range A.one.base)
    (f0 : Γ(A.carrier,O))
    (hf0 : (A.identityDivisorModule n).presheaf.map (homOfLE (hO.trans inf_le_left)).op w.left =
      f0 • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O))) :
    ∃ f1 : Γ(A.carrier,V),
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) V f1 = w.right ∧
      (Scheme.Modules.presheaf
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
        (homOfLE hO).op w.overlap =
      f0 - A.carrier.presheaf.map (homOfLE (hO.trans inf_le_right)).op f1 := by
  obtain ⟨f1,hf1⟩ := A.identityPrincipalPartsProjection_section_kernel n V w.right
    (A.identityPrincipalParts_section_eq_zero_of_disjoint_image V hV n _)
  refine ⟨f1,hf1,?_⟩
  have hunit : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O f0 =
      f0 • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O)) := by
    simpa only [smul_eq_mul, mul_one] using!
      (Scheme.Modules.Hom.app_smul (A.unitToIdentityDivisor n) f0 (1 : Γ(A.carrier,O)))
  apply A.unitToIdentityDivisor_app_injective n O
  rw [moduleHom_app_restrict, w.difference, map_sub, moduleRestriction_comp,
    moduleRestriction_comp, hf0, ← hunit, map_sub]
  congr 1
  exact ((moduleHom_app_restrict (A.unitToIdentityDivisor n) (hO.trans inf_le_right) f1).trans
    (congrArg ((A.identityDivisorModule n).presheaf.map
      (homOfLE (hO.trans inf_le_right)).op) hf1)).symm

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsMVWitness.offIdentity_difference

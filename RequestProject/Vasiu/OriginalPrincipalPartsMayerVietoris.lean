import RequestProject.Vasiu.OriginalPrincipalPartsAffineLift
import RequestProject.Vasiu.ModuleMayerVietorisClass
import RequestProject.Vasiu.IdentityPrincipalPartsDerivedObstruction

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original identity-divisor SES witnesses with produced affine lifts
and literal native Mayer--Vietoris class. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- All data use the original positive divisor, principal-parts projection,
and connecting map. The overlap convention is first minus second. -/
structure PrincipalPartsMVWitness (n : ℕ)
    (U V : A.carrier.Opens) (hcover : U ⊔ V = ⊤)
    (z : Γ(A.identityPrincipalPartsModule n, ⊤)) where
  left : Γ(A.identityDivisorModule n, U)
  right : Γ(A.identityDivisorModule n, V)
  overlap : Γ((SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules), U ⊓ V)
  left_projection : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U left =
    (A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z
  right_projection : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) V right =
    (A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z
  difference : Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) (U ⊓ V) overlap =
    (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op left -
      (A.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op right
  connecting_class :
    moduleExtToAbelianH A.carrier
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) 1
      (A.identityPrincipalPartsDerivedObstruction n z) =
    cast (congrArg (fun W =>
      ↥(((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).H' 1 W)) hcover)
      ((_root_.Opens.mayerVietorisSquare U V).δ
        ((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
          (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) 0 1 (by omega)
        (Ext.mk₀ ((freeAbelianOpenHomEquiv (U ⊓ V)
          ((SheafOfModules.toSheaf.{u} A.carrier.ringCatSheaf).obj
            (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules))).symm overlap)))

theorem exists_principalPartsMVWitness (n : ℕ)
    (U V : A.carrier.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hcover : U ⊔ V = ⊤) (z : Γ(A.identityPrincipalPartsModule n, ⊤)) :
    Nonempty (A.PrincipalPartsMVWitness n U V hcover z) := by
  obtain ⟨a, ha⟩ := A.identityPrincipalPartsProjection_affine_surjective n hU
    ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z)
  obtain ⟨b, hb⟩ := A.identityPrincipalPartsProjection_affine_surjective n hV
    ((A.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op z)
  obtain ⟨c, hc, hclass⟩ := moduleExtToAbelianH_exists_mayerVietoris_class
    (A.identityDivisorShortComplex_shortExact n) U V hcover z a b ha hb
  exact ⟨⟨a, b, c, ha, hb, hc, hclass⟩⟩

end VasiuICM.AbelianSchemeCore


#print axioms VasiuICM.AbelianSchemeCore.exists_principalPartsMVWitness

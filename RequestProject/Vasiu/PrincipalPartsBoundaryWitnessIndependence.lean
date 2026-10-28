import RequestProject.Vasiu.PrincipalPartsBoundaryZeroLift

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsCechWitness.boundaryClass_eq
    {n : ℕ} {W : A.carrier.Opens} {ι : Type u}
    {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
    {z : Γ(A.identityPrincipalPartsModule n,W)}
    (w v : A.PrincipalPartsCechWitness n W U hUW z) :
    PrincipalPartsCechWitness.boundaryClass A w =
      PrincipalPartsCechWitness.boundaryClass A v := by
  classical
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule n
  let inc := A.unitToIdentityDivisor n
  let π := A.identityPrincipalPartsProjection n
  have hlift (i : ι) : ∃ a : Γ(A.carrier,U i),
      Scheme.Modules.Hom.app inc (U i) a = w.localLift i - v.localLift i := by
    apply A.identityPrincipalPartsProjection_section_kernel n (U i)
    rw [map_sub,w.projection,v.projection,sub_self]
  choose a ha using hlift
  let a₀ : C0 A.hom O U := a
  have hd : differential A.hom O U a₀ =
      PrincipalPartsCechWitness.cochain A w -
        PrincipalPartsCechWitness.cochain A v := by
    funext ij
    apply A.unitToIdentityDivisor_app_injective n (U ij.1 ⊓ U ij.2)
    change Scheme.Modules.Hom.app inc _
      (O.presheaf.map (homOfLE inf_le_left).op (a ij.1) -
       O.presheaf.map (homOfLE inf_le_right).op (a ij.2)) =
      Scheme.Modules.Hom.app inc _ (w.overlap ij.1 ij.2 - v.overlap ij.1 ij.2)
    have hleft := moduleHom_app_restrict inc (show U ij.1 ⊓ U ij.2 ≤ U ij.1 from inf_le_left) (a ij.1)
    have hright := moduleHom_app_restrict inc (show U ij.1 ⊓ U ij.2 ≤ U ij.2 from inf_le_right) (a ij.2)
    rw [map_sub,map_sub,hleft,hright,ha,ha]
    change (A.identityDivisorModule n).presheaf.map _ (w.localLift ij.1 - v.localLift ij.1) -
      (A.identityDivisorModule n).presheaf.map _ (w.localLift ij.2 - v.localLift ij.2) =
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) _ (w.overlap ij.1 ij.2) -
      Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) _ (v.overlap ij.1 ij.2)
    rw [map_sub,map_sub,w.difference,v.difference]
    abel
  apply sub_eq_zero.mp
  change (LinearMap.range (differential A.hom O U)).mkQ
      (PrincipalPartsCechWitness.cochain A w) -
    (LinearMap.range (differential A.hom O U)).mkQ
      (PrincipalPartsCechWitness.cochain A v) = 0
  rw [← map_sub,← hd]
  exact (LinearMap.exact_map_mkQ_range (differential A.hom O U) _).mpr ⟨a₀,rfl⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryClass_eq

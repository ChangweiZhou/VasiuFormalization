import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A genuine morphism of original principal-parts
sequences transports a chosen witness without changing ANY overlap function.
Consequently its literal first-cokernel boundary class is unchanged. This is
functoriality, not higher-order boundary surjectivity. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsCechWitness.exists_map_orders
    {n m : ℕ}
    (F : A.identityDivisorModule n ⟶ A.identityDivisorModule m)
    (J : A.identityPrincipalPartsModule n ⟶ A.identityPrincipalPartsModule m)
    (hinc : A.unitToIdentityDivisor n ≫ F = A.unitToIdentityDivisor m)
    (hπ : A.identityPrincipalPartsProjection n ≫ J =
      F ≫ A.identityPrincipalPartsProjection m)
    {W : A.carrier.Opens} {ι : Type u} {U : ι → A.carrier.Opens}
    {hUW : ∀ i, U i ≤ W} {z : Γ(A.identityPrincipalPartsModule n,W)}
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    ∃ w' : A.PrincipalPartsCechWitness m W U hUW (Hom.app J W z),
      (∀ i, w'.localLift i = Hom.app F (U i) (w.localLift i)) ∧
      (∀ i j, w'.overlap i j = w.overlap i j) ∧
      PrincipalPartsCechWitness.boundaryClass A w' =
        PrincipalPartsCechWitness.boundaryClass A w := by
  let b : ∀ i, Γ(A.identityDivisorModule m,U i) :=
    fun i => Hom.app F (U i) (w.localLift i)
  have hb (i : ι) : Hom.app (A.identityPrincipalPartsProjection m) (U i) (b i) =
      (A.identityPrincipalPartsModule m).presheaf.map (homOfLE (hUW i)).op
        (Hom.app J W z) := by
    have h := congrArg (fun μ => Hom.app μ (U i) (w.localLift i)) hπ
    change Hom.app J (U i)
      (Hom.app (A.identityPrincipalPartsProjection n) (U i) (w.localLift i)) =
        Hom.app (A.identityPrincipalPartsProjection m) (U i) (b i) at h
    rw [w.projection] at h
    exact h.symm.trans (moduleHom_app_restrict J (hUW i) z)
  have hc (i j : ι) : Hom.app (A.unitToIdentityDivisor m) (U i ⊓ U j)
      (w.overlap i j) =
      (A.identityDivisorModule m).presheaf.map (homOfLE inf_le_left).op (b i) -
      (A.identityDivisorModule m).presheaf.map (homOfLE inf_le_right).op (b j) := by
    have h := congrArg (fun μ : (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) ⟶ A.identityDivisorModule m => Hom.app μ (U i ⊓ U j) (w.overlap i j)) hinc
    change Hom.app F (U i ⊓ U j)
      (Hom.app (A.unitToIdentityDivisor n) (U i ⊓ U j) (w.overlap i j)) =
        Hom.app (A.unitToIdentityDivisor m) (U i ⊓ U j) (w.overlap i j) at h
    rw [w.difference,map_sub,moduleHom_app_restrict,moduleHom_app_restrict] at h
    exact h.symm
  exact ⟨⟨b,w.overlap,hb,hc,w.cocycle⟩,fun _ => rfl,fun _ _ => rfl,rfl⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.exists_map_orders

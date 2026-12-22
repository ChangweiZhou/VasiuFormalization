import RequestProject.Vasiu.OriginalDivisorPoleOrderMap
import RequestProject.Vasiu.OriginalPrincipalPartsWitnessFunctoriality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsCechWitness.exists_poleOrder
    (n : ℕ) {W : A.carrier.Opens} {ι : Type u}
    {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
    {z : Γ(A.identityPrincipalPartsModule 1,W)}
    (w : A.PrincipalPartsCechWitness 1 W U hUW z) :
    ∃ w' : A.PrincipalPartsCechWitness (n+1) W U hUW
        (Hom.app (A.identityPrincipalPartsPoleOrderMap n) W z),
      (∀ i, w'.localLift i = Hom.app (A.identityDivisorPoleOrderMap n)
        (U i) (w.localLift i)) ∧
      (∀ i j, w'.overlap i j = w.overlap i j) ∧
      PrincipalPartsCechWitness.boundaryClass A w' =
        PrincipalPartsCechWitness.boundaryClass A w :=
  PrincipalPartsCechWitness.exists_map_orders A (A.identityDivisorPoleOrderMap n)
    (A.identityPrincipalPartsPoleOrderMap n)
    (A.unitToIdentityDivisor_comp_poleOrderMap n)
    (A.identityPrincipalPartsProjection_comp_poleOrderMap n) w

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.exists_poleOrder

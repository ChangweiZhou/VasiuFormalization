import RequestProject.Vasiu.OriginalBoundaryActualFieldLine
import RequestProject.Vasiu.OriginalBoundaryActualFieldQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Both actual boundary maps pass every geometric field test. The global
source section is fixed; its target section and witness use the SAME E,J. -/
theorem PrincipalPartsCechWitness.actual_field_boundary_injective
    (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤)
    (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) :
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    Function.Injective ((PrincipalPartsCechWitness.boundaryLine A w).rTensor Γ(Spec (.of K),⊤)) ∧
    Function.Injective ((PrincipalPartsCechWitness.boundaryQuotientDifferential A w).rTensor
      Γ(Spec (.of K),⊤)) := by
  exact ⟨PrincipalPartsCechWitness.actual_field_boundaryLine_injective A O hpre η hη z hz U hcover w g,
    PrincipalPartsCechWitness.actual_field_boundaryQuotient_injective A O hpre η hη z hz U hcover w g⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.actual_field_boundary_injective

import RequestProject.Vasiu.OriginalBoundaryFieldTensorData
import RequestProject.Vasiu.PrincipalPartsWitnessTensorInjection
import RequestProject.Vasiu.OriginalBoundaryTensorTransport
import RequestProject.Vasiu.StructuralUnitFirstCokernelTensor
import RequestProject.Vasiu.OriginalBoundaryFieldWitness
import RequestProject.Vasiu.OriginalPrincipalPartsPullbackWitness
import RequestProject.Vasiu.LocalizedPrincipalPartsGenerator
import RequestProject.Vasiu.OriginalFieldBoundaryEndpoints
import RequestProject.Vasiu.PrimitiveBoundaryTensorInjection
import RequestProject.Vasiu.BoundaryQuotientTensorInjection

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

/-- The actual quotient differential passes every geometric field test. The global
source section is fixed; its target section and witness use the SAME E,J. -/
theorem PrincipalPartsCechWitness.actual_field_boundaryQuotient_injective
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
    Function.Injective ((PrincipalPartsCechWitness.boundaryQuotientDifferential A w).rTensor
      Γ(Spec (.of K),⊤)) := by
  classical
  let R := Γ(S,⊤)
  let D := Γ(Spec (.of K),⊤)
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨Qt,Zt,ct,ψt,EQ,E2,hct,hEQ,hsquare,hkernel⟩ :=
    PrincipalPartsCechWitness.exists_actual_field_boundary_tensor_data A O hpre η hη z hz
      U hcover w g
  exact PrincipalPartsCechWitness.boundaryQuotient_rTensor_injective_of_comparison A w ct
    ψt EQ E2 hEQ hsquare hkernel

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.actual_field_boundaryQuotient_injective

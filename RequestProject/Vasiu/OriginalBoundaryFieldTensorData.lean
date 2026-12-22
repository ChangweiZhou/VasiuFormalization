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

/-- Actual boundary comparison data over every geometric field. The global
source section is fixed; its target section and witness use the SAME E,J. -/
theorem PrincipalPartsCechWitness.exists_actual_field_boundary_tensor_data
    (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤)
    (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) :
    let Ui := fun i => (U i).1
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (Qt Zt : ModuleCat.{u} Γ(Spec (.of K),⊤)) (ct : Qt)
      (ψt : Qt →ₗ[Γ(Spec (.of K),⊤)] Zt)
      (EQ : Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)] firstCokernel A.hom M Ui ≃ₗ[Γ(Spec (.of K),⊤)] Qt)
      (E2 : Γ(Spec (.of K),⊤) ⊗[Γ(S,⊤)] C2 A.hom M Ui ≃ₗ[Γ(Spec (.of K),⊤)] Zt),
      ct ≠ 0 ∧
      (∀ d : Γ(Spec (.of K),⊤), EQ (d ⊗ₜ[Γ(S,⊤)]
        PrincipalPartsCechWitness.boundaryClass A w) = d • ct) ∧
      (∀ y, E2 ((firstCokernelDifferential A.hom M Ui).baseChange Γ(Spec (.of K),⊤) y) =
        ψt (EQ y)) ∧
      (∀ y : Qt, ψt y = 0 → ∃ d : Γ(Spec (.of K),⊤), y = d • ct) := by
  classical
  dsimp only
  let R := Γ(S,⊤)
  let D := Γ(Spec (.of K),⊤)
  letI : Field D := (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  letI : Algebra R D := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let Ui := fun i => (U i).1
  let Vi := fun i => f ⁻¹ᵁ (U i).1
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
  obtain ⟨z',w',hover,hc',hkernel⟩ :=
    PrincipalPartsCechWitness.exists_actual_field_boundary_witness A O hpre η hη z hz
      Ui hcover w g
  let c : firstCokernel A.hom M Ui := PrincipalPartsCechWitness.boundaryClass A w
  let c' : firstCokernel B.hom N Vi := PrincipalPartsCechWitness.boundaryClass B w'
  obtain ⟨EQ,E2,hsquare,hEQ₀⟩ := A.exists_boundary_class_tensor_transport g U
    (PrincipalPartsCechWitness.cochain A w) (PrincipalPartsCechWitness.cochain B w')
    (fun ij : ι × ι => hover ij.1 ij.2)
  have hEQ (d : D) : EQ (d ⊗ₜ[R] c) = d • c' := hEQ₀ d
  refine ⟨ModuleCat.of D (firstCokernel B.hom N Vi), ModuleCat.of D (C2 B.hom N Vi),
    c',firstCokernelDifferential B.hom N Vi,EQ,E2,hc',hEQ,?_,?_⟩
  · intro y
    exact LinearMap.congr_fun hsquare y
  · intro y hy
    obtain ⟨d,hd⟩ := hkernel hy
    exact ⟨d,hd.symm⟩

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.exists_actual_field_boundary_tensor_data

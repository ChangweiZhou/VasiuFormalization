import RequestProject.Vasiu.OriginalBoundaryUniversalInjection
import RequestProject.Vasiu.QuotientTensorExactness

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
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
  (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
  (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
  (z : Γ(A.identityPrincipalPartsModule 1,⊤))
  (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
    Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
  {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (hcover : (⨆ i, (U i).1) = ⊤)
  (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)

include O hpre η hη hz hcover in
theorem PrincipalPartsCechWitness.boundary_universally_exact
    (N : Type u) [AddCommGroup N] [Module Γ(S,⊤) N] :
    Function.Injective ((PrincipalPartsCechWitness.boundaryLine A w).rTensor N) ∧
    Function.Exact ((PrincipalPartsCechWitness.boundaryLine A w).rTensor N)
      ((firstCokernelDifferential A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (fun i => (U i).1)).rTensor N) := by
  have hinj := PrincipalPartsCechWitness.boundary_universally_injective A
    O hpre η hη z hz U hcover w N
  refine ⟨hinj.1,?_⟩
  exact rTensor_exact_of_quotient_injective
    (PrincipalPartsCechWitness.boundaryLine A w)
    (firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
      (fun i => (U i).1))
    (PrincipalPartsCechWitness.boundaryQuotientDifferential A w)
    (by apply LinearMap.ext; intro q; rfl) hinj.2
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundary_universally_exact

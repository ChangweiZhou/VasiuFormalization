import RequestProject.Vasiu.StructuralUnitFirstCokernelTensor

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
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) (g : T ⟶ S) {ι : Type u} [Fintype ι]

/-- A fixed literal cochain and its actual ring pullback have compatible
boundary classes under the simultaneous tensor comparisons. -/
theorem exists_boundary_class_tensor_transport (U : ι → A.carrier.affineOpens)
    (c : C1 A.hom (SheafOfModules.unit A.carrier.ringCatSheaf) (fun i => (U i).1)) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let Vi := fun i => f ⁻¹ᵁ (U i).1
    ∀ (ct : C1 B.hom N Vi),
      (∀ ij : ι × ι, ct ij = (f.app (Ui ij.1 ⊓ Ui ij.2)).hom
        (c ij : Γ(A.carrier,Ui ij.1 ⊓ Ui ij.2))) →
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
    ∃ (EQ : Γ(T,⊤) ⊗[Γ(S,⊤)] firstCokernel A.hom M Ui ≃ₗ[Γ(T,⊤)]
        firstCokernel B.hom N Vi)
      (E2 : Γ(T,⊤) ⊗[Γ(S,⊤)] C2 A.hom M Ui ≃ₗ[Γ(T,⊤)] C2 B.hom N Vi),
      E2.toLinearMap.comp ((firstCokernelDifferential A.hom M Ui).baseChange Γ(T,⊤)) =
        (firstCokernelDifferential B.hom N Vi).comp EQ.toLinearMap ∧
      (∀ d : Γ(T,⊤),
        EQ (d ⊗ₜ[Γ(S,⊤)] (LinearMap.range (differential A.hom M Ui)).mkQ c) =
          d • (LinearMap.range (differential B.hom N Vi)).mkQ ct) := by
  dsimp only
  intro ct hct
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨EQ,E2,hs,hpure⟩ := A.exists_structuralUnit_firstCokernel_C2_tensor g U
  refine ⟨EQ,E2,hs,?_⟩
  intro d
  exact (hpure d c).trans ((congrArg
    ((LinearMap.range (differential (A.baseChange g).hom
      (SheafOfModules.unit (A.baseChange g).carrier.ringCatSheaf)
      (fun i => CategoryTheory.Limits.pullback.fst A.hom g ⁻¹ᵁ (U i).1))).mkQ)
      (congrArg (fun x => d • x) (funext hct).symm)).trans (map_smul _ d ct))

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_boundary_class_tensor_transport

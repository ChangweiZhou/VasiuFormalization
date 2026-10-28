import RequestProject.Vasiu.AugmentedCechCokernelFlat
import RequestProject.Vasiu.StructuralUnitFiniteCoefficients

/-!  Actual original structural-unit first Cech
cokernel is flat over a noetherian affine base. This is C1/range(d0), NOT
H1(O): no degree-one cocycle condition or finite generation is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) {ι : Type u} [Fintype ι]

theorem structuralUnit_cech_cokernel_flat
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    Module.Flat Γ(S,⊤)
      ((C1 A.hom M Ui) ⧸ LinearMap.range (differential A.hom M Ui)) := by
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let c : C0 A.hom M Ui := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  letI : Module.Flat Γ(S,⊤) (C1 A.hom M Ui) := A.structuralUnit_C1_flat U
  exact augmentedCech_cokernel_flat c δ (A.structuralUnit_differential_unit U)
    (fun I => A.structuralUnit_coefficientH0Exact_finite U hcover haff (Γ(S,⊤) ⧸ I))

/-- An actual finite cover with flat first Cech cokernel is produced. -/
theorem exists_structuralUnit_finite_cech_cokernel_flat
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
      let Ui := fun i => (U i).1
      Module.Flat Γ(S,⊤)
        ((C1 A.hom M Ui) ⧸ LinearMap.range (differential A.hom M Ui)) := by
  obtain ⟨s,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover 0
  exact ⟨s,U,hcover,A.structuralUnit_cech_cokernel_flat U hcover haff⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_cech_cokernel_flat
#print axioms VasiuICM.AbelianSchemeCore.exists_structuralUnit_finite_cech_cokernel_flat

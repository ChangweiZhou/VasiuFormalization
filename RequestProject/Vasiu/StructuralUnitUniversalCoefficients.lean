import RequestProject.Vasiu.AugmentedCechUniversalCoefficients
import RequestProject.Vasiu.StructuralUnitCechCokernelFlat

/-!  Actual original structural-unit H0 is
universally exact in coefficients over a noetherian affine base. No finite,
flat, algebra, or reducedness hypothesis is imposed on the coefficient module.
The actual first Cech cokernel is supplied; it is not identified with H1(O). -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) {ι : Type u} [Fintype ι]

theorem structuralUnit_coefficientH0Exact_universal
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (N : Type u) [AddCommGroup N] [Module Γ(S,⊤) N] :
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let c : C0 A.hom M Ui := fun i => unitSection (U i).1
    CoefficientH0Exact (R := Γ(S,⊤)) c (differential A.hom M Ui) N := by
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let c : C0 A.hom M Ui := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  letI : Module.Flat Γ(S,⊤) (C1 A.hom M Ui) := A.structuralUnit_C1_flat U
  letI : Module.Flat Γ(S,⊤) ((C1 A.hom M Ui) ⧸ LinearMap.range δ) :=
    A.structuralUnit_cech_cokernel_flat U hcover haff
  exact coefficientH0Exact_universal_of_flat_cokernel c δ
    (A.structuralUnit_coefficientH0Exact_finite U hcover haff Γ(S,⊤)) N

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_coefficientH0Exact_universal

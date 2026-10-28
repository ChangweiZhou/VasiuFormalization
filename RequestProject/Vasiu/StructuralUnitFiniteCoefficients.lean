import RequestProject.Vasiu.StructuralUnitPrimeQuotient
import RequestProject.Vasiu.StructuralUnitCechFlat

/-! Actual structural-unit Cech H0 for every finite coefficient module
on a noetherian affine base. Flatness and prime cases are produced, not assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) {ι : Type u} [Fintype ι]

theorem structuralUnit_coefficientH0Exact_finite
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (N : Type u) [AddCommGroup N] [Module Γ(S,⊤) N] [Module.Finite Γ(S,⊤) N] :
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let c : C0 A.hom M Ui := fun i => unitSection (U i).1
    CoefficientH0Exact (R := Γ(S,⊤)) c (differential A.hom M Ui) N := by
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let c : C0 A.hom M Ui := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  letI : Module.Flat Γ(S,⊤) (C0 A.hom M Ui) := A.structuralUnit_C0_flat U
  letI : Module.Flat Γ(S,⊤) (C1 A.hom M Ui) := A.structuralUnit_C1_flat U
  exact coefficientH0Exact_of_prime_quotients c δ
    (A.structuralUnit_differential_unit U)
    (fun p => A.structuralUnit_coefficientH0Exact_primeQuotient U hcover haff p
      (A.structuralUnit_C0_flat U) (A.structuralUnit_C1_flat U)) N
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_coefficientH0Exact_finite

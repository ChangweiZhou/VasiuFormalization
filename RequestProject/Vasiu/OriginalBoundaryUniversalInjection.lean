import RequestProject.Vasiu.OriginalBoundaryActualFieldInjection
import RequestProject.Vasiu.ActualFieldCoefficientInjection
import RequestProject.Vasiu.StructuralUnitCechCokernelFlat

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

/- Actual C2 flatness uses the produced affine triple intersections. -/
theorem structuralUnit_C2_flat :
    Module.Flat Γ(S,⊤) (C2 A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
      (fun i => (U i).1)) := by
  let U3 : (ι × ι × ι) → A.carrier.affineOpens := fun ijk =>
    ⟨((U ijk.1).1 ⊓ (U ijk.2.1).1) ⊓ (U ijk.2.2).1,
      A.identityDivisor_affine_intersection
        ⟨(U ijk.1).1 ⊓ (U ijk.2.1).1,
          A.identityDivisor_affine_intersection (U ijk.1) (U ijk.2.1)⟩
        (U ijk.2.2)⟩
  exact A.structuralUnit_C0_flat U3

/- Flatness of the two ACTUAL consecutive quotients, not a finite H1 claim. -/
include O hpre η hη hz hcover in
theorem PrincipalPartsCechWitness.boundary_quotients_flat :
    Module.Flat Γ(S,⊤)
      ((firstCokernel A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (fun i => (U i).1)) ⧸ LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w)) ∧
    Module.Flat Γ(S,⊤)
      ((C2 A.hom (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)
        (fun i => (U i).1)) ⧸
          LinearMap.range (PrincipalPartsCechWitness.boundaryQuotientDifferential A w)) := by
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let Q := firstCokernel A.hom M Ui
  let α := PrincipalPartsCechWitness.boundaryLine A w
  let β := PrincipalPartsCechWitness.boundaryQuotientDifferential A w
  letI : Module.Flat Γ(S,⊤) Q := A.structuralUnit_cech_cokernel_flat U hcover
    (fun i j => A.identityDivisor_affine_intersection (U i) (U j))
  have hαgeom : ∀ (K : Type u) [Field K] (g : Spec (.of K) ⟶ S),
      letI : Algebra Γ(S,⊤) Γ(Spec (.of K),⊤) :=
        (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
      Function.Injective (α.rTensor Γ(Spec (.of K),⊤)) := by
    intro K _ g
    exact (PrincipalPartsCechWitness.actual_field_boundary_injective A
      O hpre η hη z hz U hcover w g).1
  letI : Module.Flat Γ(S,⊤) (Q ⧸ LinearMap.range α) :=
    flat_cokernel_of_actual_field_maps S α hαgeom
  refine ⟨inferInstance,?_⟩
  letI : Module.Flat Γ(S,⊤) (C2 A.hom M Ui) := A.structuralUnit_C2_flat U
  apply flat_cokernel_of_actual_field_maps S β
  intro K _ g
  exact (PrincipalPartsCechWitness.actual_field_boundary_injective A
    O hpre η hη z hz U hcover w g).2

/- Actual alpha and beta are universally injective under arbitrary coefficient
modules, even when those coefficients are neither finite nor flat. -/
include O hpre η hη hz hcover in
theorem PrincipalPartsCechWitness.boundary_universally_injective
    (N : Type u) [AddCommGroup N] [Module Γ(S,⊤) N] :
    Function.Injective ((PrincipalPartsCechWitness.boundaryLine A w).rTensor N) ∧
    Function.Injective ((PrincipalPartsCechWitness.boundaryQuotientDifferential A w).rTensor N) := by
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let Q := firstCokernel A.hom M Ui
  let α := PrincipalPartsCechWitness.boundaryLine A w
  let β := PrincipalPartsCechWitness.boundaryQuotientDifferential A w
  letI : Module.Flat Γ(S,⊤) Q := A.structuralUnit_cech_cokernel_flat U hcover
    (fun i j => A.identityDivisor_affine_intersection (U i) (U j))
  have hflat := PrincipalPartsCechWitness.boundary_quotients_flat A
    O hpre η hη z hz U hcover w
  letI : Module.Flat Γ(S,⊤) (Q ⧸ LinearMap.range α) := hflat.1
  letI : Module.Flat Γ(S,⊤) (C2 A.hom M Ui) := A.structuralUnit_C2_flat U
  constructor
  · apply rTensor_injective_universal_of_field_injective α ?_ N
    intro K _ _
    apply rTensor_injective_of_actual_field_maps S α ?_ K
    intro K' _ g
    exact (PrincipalPartsCechWitness.actual_field_boundary_injective A
      O hpre η hη z hz U hcover w g).1
  · apply rTensor_injective_universal_of_field_injective β ?_ N
    intro K _ _
    apply rTensor_injective_of_actual_field_maps S β ?_ K
    intro K' _ g
    exact (PrincipalPartsCechWitness.actual_field_boundary_injective A
      O hpre η hη z hz U hcover w g).2


end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_C2_flat
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundary_quotients_flat
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundary_universally_injective

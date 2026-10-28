import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover
import RequestProject.Vasiu.ActualCechH0Kernel
import Mathlib.LinearAlgebra.DFinsupp

/-! Actual structural-unit Cech terms are flat over the affine base.
The finite cover is arbitrary here; it will be supplied by the family. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

theorem structuralUnit_affine_sections_flat (U : A.carrier.affineOpens) :
    Module.Flat Γ(S,⊤) (baseSections A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf) U.1) := by
  dsimp only [baseSections]
  exact A.identityDivisor_affine_structureMap_flat U

theorem structuralUnit_C0_flat {ι : Type u} [Fintype ι]
    (U : ι → A.carrier.affineOpens) :
    Module.Flat Γ(S,⊤) (C0 A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf) (fun i => (U i).1)) := by
  classical
  letI : ∀ i, Module.Flat Γ(S,⊤) (baseSections A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf) (U i).1) :=
    fun i => A.structuralUnit_affine_sections_flat (U i)
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := Γ(S,⊤))).symm

theorem structuralUnit_C1_flat {ι : Type u} [Fintype ι]
    (U : ι → A.carrier.affineOpens) :
    Module.Flat Γ(S,⊤) (C1 A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf) (fun i => (U i).1)) := by
  classical
  letI : ∀ ij : ι × ι, Module.Flat Γ(S,⊤) (baseSections A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf) ((U ij.1).1 ⊓ (U ij.2).1)) :=
    fun ij => A.structuralUnit_affine_sections_flat
      ⟨(U ij.1).1 ⊓ (U ij.2).1,A.identityDivisor_affine_intersection (U ij.1) (U ij.2)⟩
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := Γ(S,⊤))).symm

theorem structuralUnit_differential_unit {ι : Type u}
    (U : ι → A.carrier.affineOpens) :
    differential A.hom (SheafOfModules.unit A.carrier.ringCatSheaf)
      (fun i => (U i).1) (fun i => unitSection (U i).1) = 0 := by
  funext ij
  change (Scheme.Modules.presheaf (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
      (homOfLE inf_le_left).op (unitSection (U ij.1).1) -
    (Scheme.Modules.presheaf (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)).map
      (homOfLE inf_le_right).op (unitSection (U ij.2).1) = 0
  rw [map_unitSection,map_unitSection,sub_self]
end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_affine_sections_flat
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_C0_flat
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_C1_flat
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_differential_unit

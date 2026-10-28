import RequestProject.Vasiu.FiniteFramedFirstCokernelC2Tensor
import RequestProject.Vasiu.ActualCechModuleIsoTransport
import Mathlib.RingTheory.Flat.Basic

/-! Actual C1 and first-cokernel flatness survive arbitrary
affine base change, using PRODUCED chart tensor comparisons. This is the
shrinking bridge; no iterated-family equality or pasting coherence is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
open Scheme.Modules
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    {ι : Type u} [Fintype ι]

theorem finite_framed_C1_firstCokernel_flat_baseChange
    (p : X ⟶ S) (g : T ⟶ S) (M : X.Modules)
    (U : ι → X.affineOpens)
    (η : ∀ i, Γ(M,(U i).1)) (hη : ∀ i, IsFrameOn (η i) (U i).1)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (haff3 : ∀ i j k, IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1))
    [Module.Flat Γ(S,⊤) (C1 p M (fun i => (U i).1))]
    [Module.Flat Γ(S,⊤) (firstCokernel p M (fun i => (U i).1))] :
    let f := CategoryTheory.Limits.pullback.fst p g
    let q := CategoryTheory.Limits.pullback.snd p g
    let P := (Scheme.Modules.pullback f).obj M
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    Module.Flat Γ(T,⊤) (C1 q P Oi) ∧
      Module.Flat Γ(T,⊤) (firstCokernel q P Oi) := by
  dsimp only
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := (g.appLE ⊤ ⊤ (by simp)).hom.toAlgebra
  obtain ⟨E0,E1,h0,hr0,hr1⟩ :=
    exists_finite_framed_tensor_square_readback p g M U η hη haff
  obtain ⟨EQ,E2,h1,hrQ⟩ :=
    exists_finite_framed_firstCokernel_C2_tensor p g M U η hη haff haff3
  exact ⟨Module.Flat.of_linearEquiv E1.symm,Module.Flat.of_linearEquiv EQ.symm⟩

end VasiuICM.ActualCech
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- The actual original divisor of the ACTUAL base-changed family inherits
flat C1 and first cokernel on the literal pulled-back cover. -/
theorem identityDivisor_C1_firstCokernel_flat_baseChange (g : T ⟶ S) (n : ℕ)
    {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (η : ∀ i, Γ(A.identityDivisorModule n,(U i).1))
    (hη : ∀ i, IsFrameOn (η i) (U i).1)
    [Module.Flat Γ(S,⊤) (C1 A.hom (A.identityDivisorModule n) (fun i => (U i).1))]
    [Module.Flat Γ(S,⊤) (firstCokernel A.hom (A.identityDivisorModule n) (fun i => (U i).1))] :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    let Oi := fun i => f ⁻¹ᵁ (U i).1
    Module.Flat Γ(T,⊤) (C1 B.hom (B.identityDivisorModule n) Oi) ∧
      Module.Flat Γ(T,⊤) (firstCokernel B.hom (B.identityDivisorModule n) Oi) := by
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let Oi := fun i => f ⁻¹ᵁ (U i).1
  have hf := finite_framed_C1_firstCokernel_flat_baseChange A.hom g
    (A.identityDivisorModule n) U η hη
    (fun i j => A.identityDivisor_affine_intersection (U i) (U j))
    (fun i j k => A.identityDivisor_affine_intersection
      ⟨(U i).1 ⊓ (U j).1,A.identityDivisor_affine_intersection (U i) (U j)⟩ (U k))
  letI : Module.Flat Γ(T,⊤) (C1 B.hom ((Scheme.Modules.pullback f).obj (A.identityDivisorModule n)) Oi) := hf.1
  letI : Module.Flat Γ(T,⊤) (firstCokernel B.hom ((Scheme.Modules.pullback f).obj (A.identityDivisorModule n)) Oi) := hf.2
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g n
  exact ⟨Module.Flat.of_linearEquiv (moduleIsoC1 B.hom Oi J).symm,
    Module.Flat.of_linearEquiv (moduleIsoFirstCokernel B.hom Oi J).symm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.ActualCech.finite_framed_C1_firstCokernel_flat_baseChange
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_C1_firstCokernel_flat_baseChange

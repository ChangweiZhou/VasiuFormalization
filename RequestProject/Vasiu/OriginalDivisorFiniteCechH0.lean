import RequestProject.Vasiu.ActualCechH0Kernel
import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual family has a produced finite
framed affine cover on which its H0 is the kernel of the original base-linear
restriction difference. Neither finite generation of the Cech terms nor
surjectivity of the difference map is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

/-- Finite Cech H0 realization for the ORIGINAL family and divisor. -/
theorem exists_identityDivisor_finite_cech_H0 (n : ℕ) :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens)
      (η : ∀ i, Γ(A.identityDivisorModule n,(U i).1)),
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i, Scheme.Modules.IsFrameOn (η i) (U i).1) ∧
      (∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) ∧
      (∀ i, (A.hom.appLE ⊤ (U i).1 (by simp)).hom.Flat) ∧
      ∃ E : ActualCech.baseSections A.hom (A.identityDivisorModule n) ⊤
          ≃ₗ[Γ(S,⊤)]
          LinearMap.ker (ActualCech.differential A.hom (A.identityDivisorModule n)
            (fun i => (U i).1)),
        ∀ (z : ActualCech.baseSections A.hom (A.identityDivisorModule n) ⊤) (i : s),
          (E z).val i = (A.identityDivisorModule n).presheaf.map
            (homOfLE (show (U i).1 ≤ ⊤ from le_top)).op z := by
  obtain ⟨s,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover n
  refine ⟨s,U,η,hcover,hη,haff,hflat,
    ActualCech.globalSectionsKernelEquiv A.hom (A.identityDivisorModule n)
      (fun i => (U i).1) hcover,?_⟩
  intro z i
  rfl

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finite_cech_H0

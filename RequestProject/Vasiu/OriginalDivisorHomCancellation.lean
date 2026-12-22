-- Original divisor hom cancellation is produced
-- from the actual identity Cartier equations on a cover of every carrier point.
import RequestProject.Vasiu.RegularFrameGlobalCancellation
import RequestProject.Vasiu.RegularEquationPositiveFrame

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The effective unit is not claimed to be an epimorphism of sheaves.
Instead regular coefficients and the actual target line frames give cancellation
for morphisms into another original divisor line sheaf. -/
theorem identityDivisor_hom_ext_of_unit_comp
    [SmoothOfRelativeDimension 1 A.hom] (m n : ℕ)
    (φ ψ : A.identityDivisorModule m ⟶ A.identityDivisorModule n)
    (he : A.unitToIdentityDivisor m ≫ φ = A.unitToIdentityDivisor m ≫ ψ) : φ = ψ := by
  classical
  choose U hx t ht hI ξ hξ hinc η hη heval hu using
    (fun x : A.carrier => A.identity_divisor_canonical_section_local m x)
  have htarget (x : A.carrier) :
      ∃ ζ : Γ(A.identityDivisorModule n,(U x).1), IsFrameOn ζ (U x).1 := by
    obtain ⟨ζ,hζ,hζu⟩ := regularEquation_positiveFrame A.one.ker
      (U x) (t x) (ht x) (hI x) n
    exact ⟨ζ,hζ⟩
  choose ζ hζ using htarget
  have hcover : (⨆ x : A.carrier, (U x).1) = ⊤ := by
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  exact moduleHom_eq_of_effective_unit_comp_of_regular_frame_cover
    (A.unitToIdentityDivisor m) φ ψ he (fun x => (U x).1) hcover
    η hη ζ hζ (fun x => t x ^ m)
    (fun x => (nonZeroDivisors Γ(A.carrier,(U x).1)).pow_mem (ht x) m) hu

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_hom_ext_of_unit_comp

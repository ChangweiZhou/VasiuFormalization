import RequestProject.Vasiu.IdentityDivisorFiniteSections
import Mathlib.Algebra.Module.FinitePresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Genuine finite presentation of the original
positive-divisor section modules, on the already produced neighborhoods.
The reduced locally noetherian hypotheses are essential to the current
structural-functions proof; no arbitrary-base extension is claimed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]
  [AlgebraicGeometry.IsReduced (Spec (CommRingCat.of R))]
  [IsLocallyNoetherian (Spec (CommRingCat.of R))]

theorem exists_identityDivisor_finitelyPresented_sections (s : Spec (CommRingCat.of R)) :
    ∃ V : (Spec (CommRingCat.of R)).affineOpens, s ∈ V.1 ∧
      ∀ n : ℕ, Module.FinitePresentation Γ(Spec (CommRingCat.of R), V.1)
        Γ((Scheme.Modules.pushforward A.hom).obj (A.identityDivisorModule n), V.1) := by
  obtain ⟨V, hs, hV⟩ := A.exists_identityDivisor_finite_sections s
  refine ⟨V, hs, fun n => ?_⟩
  letI : IsNoetherianRing Γ(Spec (CommRingCat.of R), V.1) :=
    IsLocallyNoetherian.component_noetherian V
  letI := hV n
  exact Module.finitePresentation_of_finite _ _

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_finitelyPresented_sections

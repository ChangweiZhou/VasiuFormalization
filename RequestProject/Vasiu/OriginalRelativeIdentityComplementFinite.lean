import RequestProject.Vasiu.OriginalRelativeFieldMapFinite
import RequestProject.Vasiu.ProperFiniteFibreReceiver

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S Y : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Relative finiteness for the SAME actual original morphism. Its exact
identity-complement inverse image forces every actual field base change to
be finite; cartesian residue squares then give native quasi-finiteness.
No fibre identification, finite-map premise, or target integrality is supplied. -/
theorem isFinite_of_identityComplement_preimage
    (q : Y ⟶ S) [IsSeparated q] (g : A.carrier ⟶ Y)
    (hover : g ≫ q = A.hom) (W : Y.Opens)
    (hW : g ⁻¹ᵁ W = A.identityComplement) : IsFinite g := by
  letI : IsProper (g ≫ q) := by rw [hover]; infer_instance
  letI : IsProper g := IsProper.of_comp g q
  apply isFinite_of_isProper_of_finite_cartesian_fibres g
  intro y
  refine ⟨pullback A.hom (Y.fromSpecResidueField y ≫ q),
    pullback q (Y.fromSpecResidueField y ≫ q),
    overMorphismBaseChange A.hom q g hover (Y.fromSpecResidueField y ≫ q),
    overMorphismFiberToBaseChange A.hom q g hover y,
    overMorphismResidueSection q y,?_,
    overMorphismFiberToBaseChange_isPullback A.hom q g hover y⟩
  exact A.overMorphismBaseChange_isFinite_of_identityComplement_preimage q g hover W hW
    (K := Y.residueField y) (Y.fromSpecResidueField y ≫ q)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.isFinite_of_identityComplement_preimage

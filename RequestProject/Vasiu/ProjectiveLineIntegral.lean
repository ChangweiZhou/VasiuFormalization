import RequestProject.Vasiu.ProjectiveLineDominance
import RequestProject.Vasiu.ProjectiveLineTwoChartCover
import Mathlib.AlgebraicGeometry.Properties

/-! Actual projective-line integrality from its literal two polynomial charts
and the already constructed dense zero homogeneous point. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.ProjectiveLine

theorem isReduced_stalk_in_chart (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) (x : P1Proj K)
    (hx : x ∈ Proj.basicOpen (P1Grading K) (Xc i)) :
    _root_.IsReduced ((P1Proj K).presheaf.stalk x) := by
  let e := chartEquiv (R := K) i j hij
  letI : _root_.IsReduced (HomogeneousLocalization.Away (P1Grading K) (Xc i)) :=
    isReduced_of_injective e.toRingHom e.injective
  let f := Proj.awayι (P1Grading K) (Xc i) (Xc_mem i) one_pos
  have hr : x ∈ f.opensRange := by
    rwa [Proj.opensRange_awayι]
  obtain ⟨y, rfl⟩ := hr
  exact isReduced_of_injective (f.stalkMap y).hom
    (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.injective

theorem p1_isIntegral (K : Type u) [Field K] : IsIntegral (P1Proj K) := by
  letI : IrreducibleSpace (P1Proj K) := by
    apply (irreducibleSpace_def _).mpr
    rw [show (⊤ : Set (P1Proj K)) = Set.univ from rfl,
      ← closure_zeroHomogeneousPoint K]
    exact isIrreducible_singleton.closure
  letI (x : P1Proj K) : _root_.IsReduced ((P1Proj K).presheaf.stalk x) := by
    have hx : x ∈ U₀ K ⊔ U₁ K := by rw [P1_cover]; trivial
    rcases hx with h | h
    · exact isReduced_stalk_in_chart K 0 1 (by decide) x h
    · exact isReduced_stalk_in_chart K 1 0 (by decide) x h
  letI : IsReduced (P1Proj K) := isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced (P1Proj K)

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.p1_isIntegral

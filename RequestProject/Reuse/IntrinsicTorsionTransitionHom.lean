import RequestProject.Crystalline.TorsionHom
import RequestProject.Crystalline.IntrinsicTorsionDivisibility

/-! The actual divisibility transition between intrinsic torsion schemes preserves groups. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)
variable {m n : ℕ} (hmn : m ∣ n)

/-- The existing literal transition, viewed over the base. -/
def torsionInclusionOfDvdOver : (G.torsion m).overObj ⟶ (G.torsion n).overObj :=
  Over.homMk (G.torsionInclusionOfDvd hmn) (G.torsionInclusionOfDvd_over hmn)

@[simp] theorem torsionInclusionOfDvdOver_left :
    (G.torsionInclusionOfDvdOver hmn).left = G.torsionInclusionOfDvd hmn := rfl

/-- The over-base factorization is the original torsion inclusion. -/
theorem torsionInclusionOfDvdOver_comp_incl :
    G.torsionInclusionOfDvdOver hmn ≫ G.torsionInclOver n = G.torsionInclOver m := by
  apply Over.OverMorphism.ext
  exact G.torsionInclusionOfDvd_incl hmn

/-- Group compatibility is derived by cancellation through the actual torsion inclusion. -/
theorem torsionInclusionOfDvdOver_isMonHom :
    IsMonHom (G.torsionInclusionOfDvdOver hmn) := by
  haveI : Mono (G.torsionInclOver n).left := by
    change Mono (G.torsionIncl n)
    infer_instance
  haveI : Mono (G.torsionInclOver n) := Over.mono_of_mono_left _
  apply isMonHom_of_pointwise
  · intro Y
    apply (cancel_mono (G.torsionInclOver n)).1
    simp only [Category.assoc, torsionInclusionOfDvdOver_comp_incl, MonObj.one_comp]
  · intro Y a b
    apply (cancel_mono (G.torsionInclOver n)).1
    simp only [Category.assoc, torsionInclusionOfDvdOver_comp_incl, MonObj.mul_comp]

end VasiuICM.CommGroupSchemeOver

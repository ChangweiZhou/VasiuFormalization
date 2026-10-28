import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! Actual native gluing finiteness from finite affine charts and affine
pair schemes. The pair condition is used through its native Cartesian
witness; an affine cover alone would not imply quasi-separatedness. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

theorem affineGlueData_compactSpace (G : Scheme.GlueData.{u}) [Finite G.J]
    [∀ i : G.J, IsAffine (G.U i)] : CompactSpace G.glued := by
  letI : Finite G.openCover.I₀ := by
    change Finite G.J
    infer_instance
  letI (i : G.openCover.I₀) : IsAffine (G.openCover.X i) := by
    change IsAffine (G.U i)
    infer_instance
  exact G.openCover.compactSpace

theorem affineGlueData_quasiSeparatedSpace (G : Scheme.GlueData.{u})
    [∀ i : G.J, IsAffine (G.U i)] [∀ ij : G.J × G.J, IsAffine (G.V ij)] :
    QuasiSeparatedSpace G.glued := by
  letI := HasAffineProperty.isLocal_affineProperty @QuasiCompact
  rw [← quasiCompact_affineProperty_iff_quasiSeparatedSpace G.glued.toSpecΓ]
  letI (i : G.openCover.I₀) : IsAffine (G.openCover.X i) := by
    change IsAffine (G.U i)
    infer_instance
  apply AffineTargetMorphismProperty.diagonal_of_openCover_source
    (Q := fun X _ _ _ => CompactSpace X) G.glued.toSpecΓ G.openCover
  intro i j
  change CompactSpace (pullback (G.ι i) (G.ι j) : Scheme)
  let H : IsPullback (G.f i j) (G.t i j ≫ G.f j i) (G.ι i) (G.ι j) :=
    IsPullback.of_isLimit (G.vPullbackConeIsLimit i j)
  letI : IsAffine (pullback (G.ι i) (G.ι j)) := IsAffine.of_isIso H.isoPullback.inv
  infer_instance

end VasiuICM
#print axioms VasiuICM.affineGlueData_compactSpace
#print axioms VasiuICM.affineGlueData_quasiSeparatedSpace

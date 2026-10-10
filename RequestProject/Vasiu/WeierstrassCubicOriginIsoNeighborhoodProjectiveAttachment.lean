import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodAffineInverse
import RequestProject.Vasiu.WeierstrassCubicAffineDominance
import RequestProject.Vasiu.SchemeSeparatedEquality
import RequestProject.Vasiu.WeierstrassCubicVariableChangeAffineSections

/-! # Attaching the recovered affine coordinates to the original projective map

The accepted affine-chart density theorem and separatedness identify
original projective morphisms from their actual affine restrictions. Once
the transformed curve identity is known, the recovered base/x/y formulas
therefore identify the original isomorphism with the already constructed
projective variable-change map.

Source-only: this new module has not yet been compiler-checked.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory
universe u
variable {A : Type u} [CommRing A]

theorem projectiveHom_eq_of_affine_restriction
    (W W' : WeierstrassCurve A)
    (f g : projectiveScheme W ⟶ projectiveScheme W')
    (hf : f ≫ structureMorphism W' = structureMorphism W)
    (hg : g ≫ structureMorphism W' = structureMorphism W)
    (hAffine : affineChartInclusion W ≫ f = affineChartInclusion W ≫ g) : f = g := by
  letI : IsSeparated (structureMorphism W') := by
    dsimp only [structureMorphism]
    infer_instance
  exact schemeMorphisms_eq_of_schemeTheoreticallyDominant (structureMorphism W')
    (hf.trans hg.symm) (affineChartInclusion W) hAffine

theorem affineRingHom_eq_variableChange_of_coordinates
    (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)
    (F : AffineCoordinateRing W →+* AffineCoordinateRing (v • W))
    (hbase : ∀ a, F (algebraMap A (AffineCoordinateRing W) a) =
      algebraMap A (AffineCoordinateRing (v • W)) a)
    (hx : F (affineX W) = algebraMap A (AffineCoordinateRing (v • W)) v.r +
      algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 2) * affineX (v • W))
    (hy : F (affineY W) = algebraMap A (AffineCoordinateRing (v • W)) v.t +
      algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 2 * v.s) * affineX (v • W) +
      algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 3) * affineY (v • W)) :
    F = affineVariableChangeRingHom W v := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro a
      change F (algebraMap A (AffineCoordinateRing W) a) =
        affineVariableChangeRingHom W v (algebraMap A (AffineCoordinateRing W) a)
      rw [hbase, affineVariableChangeRingHom_base]
    · change F (affineX W) = affineVariableChangeRingHom W v (affineX W)
      rw [hx, affineVariableChangeRingHom_X]
      exact add_comm _ _
  · change F (affineY W) = affineVariableChangeRingHom W v (affineY W)
    rw [hy, affineVariableChangeRingHom_Y, mul_comm v.s ((v.u : A) ^ 2)]
    ac_rfl

/-- The original isomorphism is the existing projective variable change
as soon as the recovered curve identity and coordinate formulas are supplied. -/
theorem originPreservingIso_eq_projectiveVariableChange_of_coordinates
    (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)
    (e : projectiveScheme (v • W) ≅ projectiveScheme W)
    (hO : yOriginSection (v • W) ≫ e.hom = yOriginSection W)
    (he : e.hom ≫ structureMorphism W = structureMorphism (v • W))
    (hx : affineChartRingHomOfOriginPreservingIso (v • W) W e hO (affineX W) =
      algebraMap A (AffineCoordinateRing (v • W)) v.r +
        algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 2) * affineX (v • W))
    (hy : affineChartRingHomOfOriginPreservingIso (v • W) W e hO (affineY W) =
      algebraMap A (AffineCoordinateRing (v • W)) v.t +
        algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 2 * v.s) * affineX (v • W) +
        algebraMap A (AffineCoordinateRing (v • W)) ((v.u : A) ^ 3) * affineY (v • W)) :
    e.hom = projectiveVariableChange W v := by
  have hF := affineRingHom_eq_variableChange_of_coordinates W v
    (affineChartRingHomOfOriginPreservingIso (v • W) W e hO)
    (affineChartRingHomOfOriginPreservingIso_base (v • W) W e hO he) hx hy
  have hAffine := affineChartMapOfOriginPreservingIso_inclusion (v • W) W e hO
  rw [← affineChartRingHomOfOriginPreservingIso_spec (v • W) W e hO, hF] at hAffine
  apply projectiveHom_eq_of_affine_restriction (v • W) W e.hom
    (projectiveVariableChange W v) he (projectiveVariableChange_over W v)
  exact hAffine.symm.trans (affineChartInclusion_projectiveVariableChange W v).symm

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveHom_eq_of_affine_restriction
#print axioms VasiuICM.WeierstrassCubic.affineRingHom_eq_variableChange_of_coordinates
#print axioms VasiuICM.WeierstrassCubic.originPreservingIso_eq_projectiveVariableChange_of_coordinates

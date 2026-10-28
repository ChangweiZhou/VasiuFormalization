import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Separatedness of the SAME native glued structure morphism from closed
pair-to-relative-product maps. Native pair pullbacks, not merely a source
cover, identify these maps with the diagonal's affine restrictions. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

def gluePairRelativeProductMap (G : Scheme.GlueData.{u}) {S : Scheme.{u}}
    (p0 : G.glued ⟶ S) (i j : G.J) :
    G.V (i,j) ⟶ pullback (G.ι i ≫ p0) (G.ι j ≫ p0) :=
  (IsPullback.of_isLimit (G.vPullbackConeIsLimit i j)).isoPullback.hom ≫
    pullback.mapDesc (G.ι i) (G.ι j) p0

@[reassoc] theorem gluePairRelativeProductMap_fst (G : Scheme.GlueData.{u})
    {S : Scheme.{u}} (p0 : G.glued ⟶ S) (i j : G.J) :
    gluePairRelativeProductMap G p0 i j ≫ pullback.fst _ _ = G.f i j := by
  simp [gluePairRelativeProductMap,pullback.mapDesc,pullback.map,Category.assoc]
  rfl

@[reassoc] theorem gluePairRelativeProductMap_snd (G : Scheme.GlueData.{u})
    {S : Scheme.{u}} (p0 : G.glued ⟶ S) (i j : G.J) :
    gluePairRelativeProductMap G p0 i j ≫ pullback.snd _ _ = G.t i j ≫ G.f j i := by
  simp [gluePairRelativeProductMap,pullback.mapDesc,pullback.map,Category.assoc]
  rfl

theorem glueData_isSeparated_of_pairMaps (G : Scheme.GlueData.{u})
    {S : Scheme.{u}} [IsAffine S] (p0 : G.glued ⟶ S)
    [∀ i : G.J, IsAffine (G.U i)]
    (hc : ∀ i j : G.J, IsClosedImmersion (gluePairRelativeProductMap G p0 i j)) :
    IsSeparated p0 := by
  apply (isSeparated_iff p0).mpr
  change MorphismProperty.diagonal @IsClosedImmersion p0
  apply (HasAffineProperty.iff_of_isAffine
    (P := MorphismProperty.diagonal @IsClosedImmersion)).mpr
  letI := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  letI (i : G.openCover.I₀) : IsAffine (G.openCover.X i) := by
    change IsAffine (G.U i)
    infer_instance
  apply AffineTargetMorphismProperty.diagonal_of_openCover_source
    (Q := fun X _ f => IsAffine X ∧ Function.Surjective f.appTop) p0 G.openCover
  intro i j
  have hmap : IsClosedImmersion (pullback.mapDesc (G.ι i) (G.ι j) p0) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
      (IsPullback.of_isLimit (G.vPullbackConeIsLimit i j)).isoPullback.hom _).mp (hc i j)
  letI := hmap
  exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp hmap

end VasiuICM
#print axioms VasiuICM.glueData_isSeparated_of_pairMaps

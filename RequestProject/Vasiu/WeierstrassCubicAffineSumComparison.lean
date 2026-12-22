import RequestProject.Vasiu.WeierstrassCubicAffineCommutativity

/-! # Comparing the actual affine sum with a normalized chart map

The comparison pulls back the checked four-chart cover along an arbitrary
ring-valued affine pair. Thus later input charts only need to supply their
actual coefficient map and cross-minor identities against the two cleared
triples, rather than repeat the gluing argument.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
variable {R : Type u} [CommRing R]

theorem affinePairSum_compare_normalized
    (f : SecantPairRing W →+* R) (P : Fin 3 → R)
    (D : NormalizedCubicChart W (f.comp (algebraMap A (SecantPairRing W))) P)
    (hc : ∀ (b : Bool) (i j : Fin 3),
      f (affineAdditionTriple W b i) * P j = f (affineAdditionTriple W b j) * P i) :
    Spec.map (CommRingCat.ofHom f) ≫ affinePairSum W = D.toScheme := by
  let C := (clearedAdditionAffinePairCover W).openCover
  let F := Spec.map (CommRingCat.ofHom f)
  apply Scheme.Cover.hom_ext (C.pullback₁ F)
  intro i
  change Fin 4 at i
  let S := (C.pullback₁ F).X i
  let v := (C.pullback₁ F).f i
  let r := C.pullbackHom F i
  have hw : r ≫ (clearedAdditionAffinePairCover W).f i = v ≫ F :=
    C.pullbackHom_map F i
  apply S.affineOpenCover.openCover.hom_ext
  intro k
  let lmap := Spec.preimage (S.affineOpenCover.f k ≫ r)
  let rmap := Spec.preimage (S.affineOpenCover.f k ≫ v)
  have hl : Spec.map lmap = S.affineOpenCover.f k ≫ r := Spec.map_preimage _
  have hr : Spec.map rmap = S.affineOpenCover.f k ≫ v := Spec.map_preimage _
  have heq : Spec.map lmap ≫ additionChartInclusion W i = Spec.map rmap ≫ F := by
    rw [hl, hr, additionChartInclusion_eq_cover]
    simpa only [Category.assoc] using! congrArg (fun h => S.affineOpenCover.f k ≫ h) hw
  have hring : lmap.hom.comp (additionChartPairMap W i) = rmap.hom.comp f := by
    simp only [additionChartInclusion, F, ← Spec.map_comp] at heq
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective heq)
  have he (a : SecantPairRing W) :
      lmap.hom (additionChartPairMap W i a) = rmap.hom (f a) :=
    DFunLike.congr_fun hring a
  have hcmp : ((additionNormalizedChart W i).map lmap.hom).toScheme =
      (D.map rmap.hom).toScheme := by
    apply NormalizedCubicChart.compare
    · apply RingHom.ext
      intro a
      exact he (algebraMap A (SecantPairRing W) a)
    · intro a b
      change lmap.hom (additionChartPairMap W i
          (affineAdditionTriple W (additionChartTangent i) a)) * rmap.hom (P b) =
        lmap.hom (additionChartPairMap W i
          (affineAdditionTriple W (additionChartTangent i) b)) * rmap.hom (P a)
      rw [he, he]
      simpa only [map_mul] using! congrArg rmap.hom (hc (additionChartTangent i) a b)
  rw [NormalizedCubicChart.map_toScheme, NormalizedCubicChart.map_toScheme] at hcmp
  change Spec.map lmap ≫ additionChartSum W i = Spec.map rmap ≫ D.toScheme at hcmp
  rw [hl, hr, ← additionChartSum_eq_restriction] at hcmp
  have h' : S.affineOpenCover.f k ≫
      (r ≫ (clearedAdditionAffinePairCover W).f i) ≫ affinePairSum W =
      S.affineOpenCover.f k ≫ v ≫ D.toScheme := by
    simpa only [Category.assoc] using! hcmp
  rw [hw] at h'
  simpa only [Category.assoc] using! h'

def normalizedYCoordinates (g : YAffineRing W →+* R) : Fin 3 → R :=
  ![g (affineU W), 1, g (affineV W)]

/-- A direct Y-output comparison for any actual ring map out of the affine
pair. Only coefficient equality and the two families of cross minors remain
to be supplied by the caller's own explicit formulas. -/
theorem affinePairSum_compare_Y
    (f : SecantPairRing W →+* R) (g : YAffineRing W →+* R)
    (hb : ∀ a, g ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      f (algebraMap A (SecantPairRing W) a))
    (hc : ∀ (b : Bool) (i j : Fin 3),
      f (affineAdditionTriple W b i) * normalizedYCoordinates W g j =
        f (affineAdditionTriple W b j) * normalizedYCoordinates W g i) :
    Spec.map (CommRingCat.ofHom f) ≫ affinePairSum W =
      Spec.map (CommRingCat.ofHom g) ≫
        (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι := by
  let D : NormalizedCubicChart W (f.comp (algebraMap A (SecantPairRing W)))
      (normalizedYCoordinates W g) :=
    { isY := true
      hom := g
      inverse := 1
      inverse_spec := by
        change (1 : R) * 1 = 1
        exact mul_one _
      base_spec := hb
      coord_spec := by
        intro i
        fin_cases i <;> dsimp [normalizedChartCoord, normalizedYCoordinates] <;>
          simp only [map_one, mul_one] <;> rfl }
  exact affinePairSum_compare_normalized W f (normalizedYCoordinates W g) D hc

end VasiuICM.WeierstrassCubic

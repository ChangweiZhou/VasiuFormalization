import RequestProject.Vasiu.WeierstrassCubicVariableChangeSecantFormulas
import RequestProject.Vasiu.WeierstrassCubicDoubleSecantGeometry

/-! # Actual admissible variable changes preserve the projective addition

The original admissible coordinate change commutes with the actual secant
formula. The already proved schematically dominant secant open and
separatedness extend this equality to the entire relative square.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
private theorem spec_square_of_ring_square
    {B C D E : Type u} [CommRing B] [CommRing C] [CommRing D] [CommRing E]
    (f : B →+* C) (g : C →+* E) (h : B →+* D) (k : D →+* E)
    (he : g.comp f = k.comp h) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom k) ≫ Spec.map (CommRingCat.ofHom h) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact he

variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) (v : WeierstrassCurve.VariableChange A)

@[reassoc] theorem secantSum_projectiveVariableChange :
    secantSum (v • W) ≫ projectiveVariableChange W v =
      Spec.map (CommRingCat.ofHom (secantVariableChangeMap W v)) ≫ secantSum W := by
  simp only [secantSum, Category.assoc, affineChartInclusion_projectiveVariableChange]
  have hs := spec_square_of_ring_square (affineVariableChangeRingHom W v)
    (secantSumRingHom (v • W)) (secantSumRingHom W) (secantVariableChangeMap W v)
    (secantSumRingHom_variableChange W v).symm
  simpa only [Category.assoc] using!
    congrArg (fun f : Spec (CommRingCat.of (SecantRing (v • W))) ⟶
      Spec (CommRingCat.of (AffineCoordinateRing W)) => f ≫ affineChartInclusion W) hs

/-- The induced variable change on the actual relative projective square. -/
def projectiveSquareVariableChange : ProjectiveSquare (v • W) ⟶ ProjectiveSquare W :=
  pullback.map _ _ _ _ (projectiveVariableChange W v) (projectiveVariableChange W v)
    (𝟙 _)
    (by simp only [projectiveVariableChange_over, Category.comp_id])
    (by simp only [projectiveVariableChange_over, Category.comp_id])

@[reassoc] theorem projectiveSquareVariableChange_fst :
    projectiveSquareVariableChange W v ≫
      pullback.fst (structureMorphism W) (structureMorphism W) =
    pullback.fst (structureMorphism (v • W)) (structureMorphism (v • W)) ≫
      projectiveVariableChange W v := by
  simp only [projectiveSquareVariableChange, pullback.map, pullback.lift_fst]

@[reassoc] theorem projectiveSquareVariableChange_snd :
    projectiveSquareVariableChange W v ≫
      pullback.snd (structureMorphism W) (structureMorphism W) =
    pullback.snd (structureMorphism (v • W)) (structureMorphism (v • W)) ≫
      projectiveVariableChange W v := by
  simp only [projectiveSquareVariableChange, pullback.map, pullback.lift_snd]

@[reassoc] private theorem secantVariableChangeMap_left_spec :
    Spec.map (CommRingCat.ofHom (secantLeft (v • W))) ≫
      Spec.map (CommRingCat.ofHom (affineVariableChangeRingHom W v)) =
    Spec.map (CommRingCat.ofHom (secantVariableChangeMap W v)) ≫
      Spec.map (CommRingCat.ofHom (secantLeft W)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (RingHom.ext (secantVariableChangeMap_left W v)).symm

@[reassoc] private theorem secantVariableChangeMap_right_spec :
    Spec.map (CommRingCat.ofHom (secantRight (v • W))) ≫
      Spec.map (CommRingCat.ofHom (affineVariableChangeRingHom W v)) =
    Spec.map (CommRingCat.ofHom (secantVariableChangeMap W v)) ≫
      Spec.map (CommRingCat.ofHom (secantRight W)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (RingHom.ext (secantVariableChangeMap_right W v)).symm

@[reassoc] theorem secantOpenInclusion_projectiveSquareVariableChange :
    secantOpenInclusion (v • W) ≫ projectiveSquareVariableChange W v =
      Spec.map (CommRingCat.ofHom (secantVariableChangeMap W v)) ≫ secantOpenInclusion W := by
  apply pullback.hom_ext
  · simp only [Category.assoc, projectiveSquareVariableChange_fst,
      secantOpenInclusion_fst_assoc, secantOpenInclusion_fst,
      affineChartInclusion_projectiveVariableChange, secantVariableChangeMap_left_spec_assoc]
  · simp only [Category.assoc, projectiveSquareVariableChange_snd,
      secantOpenInclusion_snd_assoc, secantOpenInclusion_snd,
      affineChartInclusion_projectiveVariableChange, secantVariableChangeMap_right_spec_assoc]

variable [W.IsElliptic]

/-- The actual variable change is compatible with the actual projective addition. -/
@[reassoc] theorem projectiveAddition_variableChange :
    projectiveAddition (v • W) ≫ projectiveVariableChange W v =
      projectiveSquareVariableChange W v ≫ projectiveAddition W := by
  letI : IsSeparated (structureMorphism W) := by
    dsimp only [structureMorphism]
    infer_instance
  have hover :
      (projectiveAddition (v • W) ≫ projectiveVariableChange W v) ≫ structureMorphism W =
        (projectiveSquareVariableChange W v ≫ projectiveAddition W) ≫ structureMorphism W := by
    simp only [Category.assoc, projectiveVariableChange_over,
      projectiveAddition_over_assoc, projectiveAddition_over,
      projectiveSquareVariableChange_fst_assoc]
  apply schemeMorphisms_eq_of_schemeTheoreticallyDominant (structureMorphism W)
    hover (secantOpenInclusion (v • W))
  rw [← Category.assoc, projectiveAddition_secant,
    secantSum_projectiveVariableChange,
    ← Category.assoc, secantOpenInclusion_projectiveSquareVariableChange,
    Category.assoc, projectiveAddition_secant]

end VasiuICM.WeierstrassCubic

import RequestProject.Vasiu.WeierstrassCubicDoubleSecantGeometry
import RequestProject.Vasiu.WeierstrassCubicSecantAssociativitySchemes

/-! # Associativity of the constructed global projective addition

The two actual iterated secant opens are schematically dominant by faithful
localization and flat base change. Their intersection remains dominant. On
that actual intersection the arbitrary-ring secant identity compares the
constructed morphisms, and the separated-target equalizer extends equality.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def rightDoubleSecantTripleInclusion : doubleSecantScheme W ⟶ ProjectiveTriple W :=
  doubleSecantTripleInclusion W ≫ projectiveTripleRotate W

instance rightDoubleSecantTripleInclusion_isOpenImmersion :
    IsOpenImmersion (rightDoubleSecantTripleInclusion W) := by
  dsimp only [rightDoubleSecantTripleInclusion]
  infer_instance

instance rightDoubleSecantTripleInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (rightDoubleSecantTripleInclusion W) := by
  dsimp only [rightDoubleSecantTripleInclusion]
  infer_instance

instance doubleSecantTripleInclusion_quasiCompact : QuasiCompact (doubleSecantTripleInclusion W) := by
  letI : Scheme.IsSeparated (projectiveScheme W) := by
    change Scheme.IsSeparated (Proj (degree W))
    infer_instance
  letI : QuasiSeparatedSpace (ProjectiveSquare W) :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.fst (structureMorphism W) (structureMorphism W))
  letI : QuasiSeparatedSpace (ProjectiveTriple W) :=
    quasiSeparatedSpace_of_quasiSeparated
      (pullback.fst (projectiveSquareStructure W) (structureMorphism W))
  infer_instance

abbrev AssociativitySecantIntersection :=
  pullback (doubleSecantTripleInclusion W) (rightDoubleSecantTripleInclusion W)

def associativitySecantInclusion : AssociativitySecantIntersection W ⟶ ProjectiveTriple W :=
  pullback.fst (doubleSecantTripleInclusion W) (rightDoubleSecantTripleInclusion W) ≫
    doubleSecantTripleInclusion W

instance associativitySecantInclusion_isSchemeTheoreticallyDominant :
    IsSchemeTheoreticallyDominant (associativitySecantInclusion W) := by
  dsimp only [associativitySecantInclusion]
  rw [pullback.condition]
  exact schemeTheoreticallyDominant_open_intersection _ _

variable [W.IsElliptic]

/-- Agreement on the actual common iterated-secant open. -/
theorem projectiveAddition_associativity_on_secants :
    associativitySecantInclusion W ≫ projectiveAdditionLeftAssociated W =
      associativitySecantInclusion W ≫ projectiveAdditionRightAssociated W := by
  let kL := pullback.fst (doubleSecantTripleInclusion W) (rightDoubleSecantTripleInclusion W)
  let kR := pullback.snd (doubleSecantTripleInclusion W) (rightDoubleSecantTripleInclusion W)
  let f₁₂ := kL ≫ Spec.map (CommRingCat.ofHom (doubleSecantFirst W))
  let f₂₃ := kR ≫ Spec.map (CommRingCat.ofHom (doubleSecantFirst W))
  let fL := kL ≫ Spec.map (CommRingCat.ofHom (doubleSecantOuter W))
  let fR := kR ≫ Spec.map (CommRingCat.ofHom (doubleSecantOuter W))
  have hw : kL ≫ doubleSecantTripleInclusion W =
      kR ≫ doubleSecantTripleInclusion W ≫ projectiveTripleRotate W := pullback.condition
  have h₂ : f₁₂ ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₂₃ ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) := by
    have h := congrArg (fun f => f ≫ projectiveTripleSecond W) hw
    simp only [Category.assoc, projectiveTripleRotate_second] at h
    simpa only [f₁₂, f₂₃, Category.assoc,
      projectiveTripleSecond, projectiveTripleFirst, doubleSecantTripleInclusion_pair12_assoc] using h
  have hL₁ : fL ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = f₁₂ ≫ secantSum W := by
    simp only [fL, f₁₂, Category.assoc, doubleSecantOuter_fst]
  have hR₁ : fR ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) = f₂₃ ≫ secantSum W := by
    simp only [fR, f₂₃, Category.assoc, doubleSecantOuter_fst]
  have hL₂ : fL ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₂₃ ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) := by
    have h := congrArg (fun f => f ≫ projectiveTripleThird W) hw
    simpa only [fL, f₂₃, Category.assoc, doubleSecantOuter_snd,
      doubleSecantTripleInclusion_third, projectiveTripleRotate_third,
      projectiveTripleSecond, doubleSecantTripleInclusion_pair12_assoc] using h
  have hR₂ : fR ≫ secantOpenInclusion W ≫
        pullback.snd (structureMorphism W) (structureMorphism W) =
      f₁₂ ≫ secantOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) := by
    have h := congrArg (fun f => f ≫ projectiveTripleFirst W) hw
    simp only [Category.assoc, projectiveTripleRotate_first] at h
    simpa only [fR, f₁₂, Category.assoc, doubleSecantOuter_snd,
      doubleSecantTripleInclusion_third,
      projectiveTripleFirst, doubleSecantTripleInclusion_pair12_assoc] using h.symm
  have hs := secantSchemeMaps_associativity W f₁₂ f₂₃ fL fR h₂ hL₁ hL₂ hR₁ hR₂
  calc
    _ = fL ≫ secantSum W := by
      simp only [associativitySecantInclusion, fL, kL, Category.assoc,
        doubleSecantTripleInclusion_leftAssociated]
    _ = fR ≫ secantSum W := hs
    _ = _ := by
      change fR ≫ secantSum W =
        (kL ≫ doubleSecantTripleInclusion W) ≫ projectiveAdditionRightAssociated W
      rw [hw]
      simp only [fR, Category.assoc, projectiveTripleRotate_rightAssociated,
        doubleSecantTripleInclusion_leftAssociated]

/-- Genuine associativity on the original relative projective triple product,
over every commutative ring, including characteristics two and three and
nonreduced bases. -/
theorem projectiveAddition_associative :
    projectiveAdditionLeftAssociated W = projectiveAdditionRightAssociated W := by
  letI : IsSeparated (structureMorphism W) := by
    dsimp only [structureMorphism]
    infer_instance
  exact schemeMorphisms_eq_of_schemeTheoreticallyDominant (structureMorphism W)
    ((projectiveAdditionLeftAssociated_over W).trans (projectiveAdditionRightAssociated_over W).symm)
    (associativitySecantInclusion W) (projectiveAddition_associativity_on_secants W)

end VasiuICM.WeierstrassCubic

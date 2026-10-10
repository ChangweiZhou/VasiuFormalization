import RequestProject.Vasiu.StandardModularLevelThreeClassifiedIntrinsicFibre
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCompatibleTransitions
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldCompatibleTransitions
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleTower

/-! # The constructed classified fibres compare as an actual level system

The input transitions are the original compatible-level forgetting morphisms
on the constructed finite packages. Their comparison squares compose the
proved marked-change and coefficient-change squares. Equality of the two
intermediate markings is transported abstractly. The resulting isomorphisms
commute with the base changes of the original distinguished-fibre transitions.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
open StandardModularUniversalProjectiveCurve

private theorem composeTransportedFibreSquares {I : Type}
    (X Y : I → Scheme) {U V PX PY OX OY : Scheme}
    {i j : I} (h : i = j) (f : U ⟶ V) (t : ∀ k, X k ⟶ Y k)
    (eX : U ≅ X i) (eY : V ≅ Y i)
    (cX : X j ≅ PX) (cY : Y j ≅ PY)
    (qX : PX ⟶ OX) (qY : PY ⟶ OY) (g : OX ⟶ OY)
    (he : f ≫ eY.hom = eX.hom ≫ t i)
    (hc : t j ≫ (cY.hom ≫ qY) = (cX.hom ≫ qX) ≫ g) :
    f ≫ (((eY ≪≫ eqToIso (congrArg Y h)) ≪≫ cY).hom ≫ qY) =
      (((eX ≪≫ eqToIso (congrArg X h)) ≪≫ cX).hom ≫ qX) ≫ g := by
  subst j
  simp only [eqToIso_refl, Iso.trans_hom, Iso.refl_hom, Category.comp_id]
  calc
    f ≫ ((eY.hom ≫ cY.hom) ≫ qY) = (f ≫ eY.hom) ≫ (cY.hom ≫ qY) := by
      simp only [Category.assoc]
    _ = (eX.hom ≫ t i) ≫ (cY.hom ≫ qY) := by rw [he]
    _ = eX.hom ≫ (t i ≫ (cY.hom ≫ qY)) := Category.assoc _ _ _
    _ = eX.hom ≫ ((cX.hom ≫ qX) ≫ g) := by rw [hc]
    _ = ((eX.hom ≫ cX.hom) ≫ qX) ≫ g := by simp only [Category.assoc]

local instance classifiedTransitions_separated {A : Type} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

local instance classifiedTransitions_dimension {A : Type} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)

local notation "φ" => originalMarkedClassifier R M
local notation "G" => projectiveCommGroupScheme M.curve
local notation "H" => projectiveCommGroupScheme (MarkedPresentation.curve (originalMarkedPullback R φ))
local notation "J" => φ (universalJInvariant R)
local notation "Q" => originalClassifiedPullbackPackage R M
local notation "P" => classifiedInputLevelPackage R M
local notation "i₀" => Subtype.val (StandardModularDistinguishedCompatible.baseLevel R)

local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

local instance classifiedTransitions_universalThree :
    Etale ((projectiveCommGroupScheme (universalCurve R)).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale (universalCurve R) 3 (coordinateThree_isUnit R)

local instance classifiedTransitions_universalLevel
    (i : StandardModularDistinguishedCompatible.Level R) :
    Etale ((projectiveCommGroupScheme (universalCurve R)).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale (universalCurve R) i.1.val i.1.isUnit

local instance classifiedTransitions_inputThree : Etale ((G).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale M.curve 3 (isUnit_of_mul_isUnit_left M.unit_condition)

local instance classifiedTransitions_inputLevel
    (i : StandardModularDistinguishedCompatible.Level R) : Etale ((G).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale M.curve i.1.val
    (originalClassifiedLevel_isUnit R M i.1)

local instance classifiedTransitions_pullbackThree : Etale ((H).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale (originalMarkedPullback R φ).curve 3
    (isUnit_of_mul_isUnit_left (originalMarkedPullback R φ).unit_condition)

local instance classifiedTransitions_pullbackLevel
    (i : StandardModularDistinguishedCompatible.Level R) : Etale ((H).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale (originalMarkedPullback R φ).curve i.1.val
    (originalClassifiedLevel_isUnit R M i.1)

private abbrev classifiedIntermediateFibre
    (c : (H).DrinfeldPoints (R := T) 3 T) (i : StandardModularDistinguishedCompatible.Level R) :
    Scheme :=
  (H).DrinfeldCompatibleLevel (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 c J (Q i₀) (Q i.1)

private def classifiedIntermediateTransition (c : (H).DrinfeldPoints (R := T) 3 T)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedIntermediateFibre R M c j ⟶ classifiedIntermediateFibre R M c i :=
  (H).drinfeldCompatibleLevelTransition (R := T) (by decide : 2 ≤ 3)
    i.1.two_le j.1.two_le i.2 hij c J (Q i₀) (Q i.1) (Q j.1)

private def classifiedCoefficientToOriginal (i : StandardModularDistinguishedCompatible.Level R) :
    classifiedIntermediateFibre R M (originalPullbackDrinfeldPoint R φ) i ⟶
      StandardModularDistinguishedCompatible.fibre R i := by
  letI : Algebra (CoordinateRing R) T := (φ).toRingHom.toAlgebra
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale _ 3 (isUnit_of_mul_isUnit_left M.unit_condition)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion i.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ i.1.val (originalClassifiedLevel_isUnit R M i.1)
  exact coefficientDrinfeldCompatibleLevelMap (B := T) (universalCurve R)
    (by decide : 2 ≤ 3) i.1.two_le i.2 (universalJInvariant R)
    (universalDrinfeldPackage R i₀) (universalDrinfeldPackage R i.1)
    (Q i₀) (Q i.1) (distinguishedDrinfeldPoint R)

private theorem classifiedCoefficientIso_first
    (i : StandardModularDistinguishedCompatible.Level R) :
    (originalClassifiedCoefficientFibreIso R M i).hom ≫
      pullback.fst (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) = classifiedCoefficientToOriginal R M i := by
  letI : Algebra (CoordinateRing R) T := (φ).toRingHom.toAlgebra
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale _ 3 (isUnit_of_mul_isUnit_left M.unit_condition)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion i.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ i.1.val (originalClassifiedLevel_isUnit R M i.1)
  exact (coefficientDrinfeldCompatibleLevel_isPullback (B := T) (universalCurve R)
    (by decide : 2 ≤ 3) i.1.two_le i.2 (universalJInvariant R)
    (universalDrinfeldPackage R i₀) (universalDrinfeldPackage R i.1)
    (Q i₀) (Q i.1) (distinguishedDrinfeldPoint R)).isoPullback_hom_fst

private theorem classifiedCoefficientToOriginal_transition
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedIntermediateTransition R M (originalPullbackDrinfeldPoint R φ) hij ≫
      classifiedCoefficientToOriginal R M i =
    classifiedCoefficientToOriginal R M j ≫
      StandardModularDistinguishedCompatible.transition R hij := by
  letI : Algebra (CoordinateRing R) T := (φ).toRingHom.toAlgebra
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale _ 3 (isUnit_of_mul_isUnit_left M.unit_condition)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion i.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ i.1.val (originalClassifiedLevel_isUnit R M i.1)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion j.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ j.1.val (originalClassifiedLevel_isUnit R M j.1)
  exact drinfeldCompatibleLevelTransition_coefficient (B := T) (universalCurve R)
    (by decide : 2 ≤ 3) i.2 i.1.two_le j.1.two_le hij (universalJInvariant R)
    (universalDrinfeldPackage R i.1) (universalDrinfeldPackage R j.1)
    (Q i.1) (Q j.1) (distinguishedDrinfeldPoint R)
    (universalDrinfeldPackage R i₀) (Q i₀)

/-- Forgetting on the actual constructed input packages retains the same base marking. -/
def classifiedInputCompatibleTransition
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedInputCompatibleFibre R M b j ⟶ classifiedInputCompatibleFibre R M b i :=
  (G).drinfeldCompatibleLevelTransition (R := T) (by decide : 2 ≤ 3)
    i.1.two_le j.1.two_le i.2 hij b J (P i₀) (P i.1) (P j.1)

@[reassoc] theorem classifiedInputCompatibleTransition_over
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedInputCompatibleTransition R M b hij ≫ classifiedInputCompatibleFibreStruct R M b i =
      classifiedInputCompatibleFibreStruct R M b j :=
  (G).drinfeldCompatibleLevelTransition_over (R := T) (by decide : 2 ≤ 3)
    i.1.two_le j.1.two_le i.2 hij b J (P i₀) (P i.1) (P j.1)

private abbrev classifiedIntermediateMarking
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    : (H).DrinfeldPoints (R := T) 3 T :=
  (originalMarkedPullback R φ).drinfeldPointsEquivOfChange
    M (originalClassifiedChange R M) (originalClassifiedChange_spec R M) 3 T b

private def classifiedMarkedFibreLeg
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (i : StandardModularDistinguishedCompatible.Level R) :
    classifiedInputCompatibleFibre R M b i ≅
      classifiedIntermediateFibre R M (classifiedIntermediateMarking R M b) i :=
  (originalMarkedPullback R φ).drinfeldCompatibleLevelIsoOfChange
    M (originalClassifiedChange R M) (originalClassifiedChange_spec R M)
    (by decide : 2 ≤ 3) i.1.two_le i.2 b J (Q i₀) (Q i.1) (P i₀) (P i.1)

private theorem classifiedMarkedFibreLeg_transition
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedInputCompatibleTransition R M b hij ≫ (classifiedMarkedFibreLeg R M b i).hom =
      (classifiedMarkedFibreLeg R M b j).hom ≫
        classifiedIntermediateTransition R M (classifiedIntermediateMarking R M b) hij :=
  (originalMarkedPullback R φ).drinfeldCompatibleLevelTransition_ofChange
    M (originalClassifiedChange R M) (originalClassifiedChange_spec R M)
    (by decide : 2 ≤ 3) i.1.two_le j.1.two_le i.2 hij b J
    (Q i₀) (Q i.1) (Q j.1) (P i₀) (P i.1) (P j.1)

/-- The constructed comparison's actual map to the original distinguished fibre. -/
def classifiedInputCompatibleFibreToOriginal
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    (i : StandardModularDistinguishedCompatible.Level R) :
    classifiedInputCompatibleFibre R M b i ⟶ StandardModularDistinguishedCompatible.fibre R i :=
  classifiedCompatibleFibreToOriginal R M b hfirst hsecond i (P i₀) (P i.1)

/-- Actual forgetting commutes with the composed comparison to the original fibres. -/
@[reassoc] theorem classifiedInputCompatibleFibreToOriginal_transition
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedInputCompatibleTransition R M b hij ≫
      classifiedInputCompatibleFibreToOriginal R M b hfirst hsecond i =
    classifiedInputCompatibleFibreToOriginal R M b hfirst hsecond j ≫
      StandardModularDistinguishedCompatible.transition R hij := by
  exact composeTransportedFibreSquares
    (fun c => classifiedIntermediateFibre R M c j)
    (fun c => classifiedIntermediateFibre R M c i)
    (originalClassifiedChange_drinfeldPoint R M b hfirst hsecond)
    (classifiedInputCompatibleTransition R M b hij)
    (fun c => classifiedIntermediateTransition R M c hij)
    (classifiedMarkedFibreLeg R M b j) (classifiedMarkedFibreLeg R M b i)
    (originalClassifiedCoefficientFibreIso R M j) (originalClassifiedCoefficientFibreIso R M i)
    (pullback.fst (StandardModularDistinguishedCompatible.struct R j)
      (Spec.map (CommRingCat.ofHom (φ).toRingHom)))
    (pullback.fst (StandardModularDistinguishedCompatible.struct R i)
      (Spec.map (CommRingCat.ofHom (φ).toRingHom)))
    (StandardModularDistinguishedCompatible.transition R hij)
    (classifiedMarkedFibreLeg_transition R M b hij)
    (by
      rw [classifiedCoefficientIso_first, classifiedCoefficientIso_first]
      exact classifiedCoefficientToOriginal_transition R M hij)

/-- Base change of the already constructed original compatible transition. -/
def classifiedOriginalPullbackTransition
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    pullback (StandardModularDistinguishedCompatible.struct R j)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) ⟶
      pullback (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) :=
  pullback.map _ _ _ _ (StandardModularDistinguishedCompatible.transition R hij) (𝟙 _) (𝟙 _)
    (by simp only [StandardModularDistinguishedCompatible.transition_over, Category.comp_id])
    (by simp only [Category.id_comp, Category.comp_id])

@[reassoc] theorem classifiedOriginalPullbackTransition_first
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedOriginalPullbackTransition R M hij ≫
      pullback.fst (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) =
    pullback.fst (StandardModularDistinguishedCompatible.struct R j)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) ≫
      StandardModularDistinguishedCompatible.transition R hij := by
  simp only [classifiedOriginalPullbackTransition, pullback.map, pullback.lift_fst]

@[reassoc] theorem classifiedOriginalPullbackTransition_over
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedOriginalPullbackTransition R M hij ≫
      pullback.snd (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (φ).toRingHom)) =
    pullback.snd (StandardModularDistinguishedCompatible.struct R j)
      (Spec.map (CommRingCat.ofHom (φ).toRingHom)) := by
  simp only [classifiedOriginalPullbackTransition, pullback.map, pullback.lift_snd, Category.comp_id]

/-- The constructed finite-fibre isomorphisms intertwine the literal nested transitions. -/
@[reassoc] theorem classifiedInputCompatibleFibreIso_transition
    (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
    {i j : StandardModularDistinguishedCompatible.Level R} (hij : i ≤ j) :
    classifiedInputCompatibleTransition R M b hij ≫
      (classifiedInputCompatibleFibreIso R M b hfirst hsecond i).hom =
    (classifiedInputCompatibleFibreIso R M b hfirst hsecond j).hom ≫
      classifiedOriginalPullbackTransition R M hij := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, classifiedOriginalPullbackTransition_first,
      classifiedInputCompatibleFibreToOriginal, classifiedCompatibleFibreToOriginal,
      classifiedInputCompatibleFibreIso] using
        classifiedInputCompatibleFibreToOriginal_transition R M b hfirst hsecond hij
  · simp only [Category.assoc, classifiedOriginalPullbackTransition_over,
      classifiedInputCompatibleFibreIso_over, classifiedInputCompatibleTransition_over]

end VasiuICM.StandardModularIntegralLevelThree

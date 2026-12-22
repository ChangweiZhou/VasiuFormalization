import RequestProject.Vasiu.StandardModularLevelThreeClassifiedBaseMarking
import RequestProject.Vasiu.StandardModularLevelThreeMarkedCompatibleComparison
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLevel
import RequestProject.Vasiu.WeierstrassCubicCoefficientDrinfeldCompatibleLevel

/-! # The classified marked fibre is the original modular fibre pullback

The classifier and admissible change are computed from the actual marked
equation. The marked-change comparison, equality with the original pulled-back
basis, and coefficient-fibre comparison are composed. The target is the existing
distinguished modular fibre, and the second projection is the original base map.
The intermediate packages are the actual coefficient tensor packages. Only the
input equation's existing finite-level packages are supplied.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
open StandardModularUniversalProjectiveCurve

private def transportClassifiedFibreTarget {I : Type} (X : I → Scheme)
    {Y : Scheme} {i j : I} (h : i = j) (e : Y ≅ X i) : Y ≅ X j :=
  e ≪≫ eqToIso (congrArg X h)

private theorem transportClassifiedFibreTarget_over {I : Type} (X : I → Scheme)
    {Y S : Scheme} {i j : I} (h : i = j) (e : Y ≅ X i)
    (f : ∀ k, X k ⟶ S) (g : Y ⟶ S) (he : e.hom ≫ f i = g) :
    (transportClassifiedFibreTarget X h e).hom ≫ f j = g := by
  subst j
  simpa only [transportClassifiedFibreTarget, eqToIso_refl, Iso.trans_hom,
    Iso.refl_hom, Category.comp_id] using he

local instance classifiedCompatibleFibre_separated {A : Type} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

local instance classifiedCompatibleFibre_dimension {A : Type} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme W).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension W

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)

/-- The existing computed original-ring classifier of the marked equation. -/
def originalMarkedClassifier : CoordinateRing R →ₐ[R] T :=
  markedPresentationClassifyingEquiv R (markedPresentationClass M)

/-- The constructed unique admissible change from the original pullback. -/
def originalClassifiedChange : WeierstrassCurve.VariableChange T :=
  Classical.choose (MarkedPresentation.existsUnique_variableChange
    (originalMarkedPullback_equivalent R M))

theorem originalClassifiedChange_spec :
    (originalMarkedPullback R (originalMarkedClassifier R M)).variableChange
      (originalClassifiedChange R M) = M :=
  (Classical.choose_spec (MarkedPresentation.existsUnique_variableChange
    (originalMarkedPullback_equivalent R M))).1

theorem originalMarkedClassifier_unique
    (phi : CoordinateRing R →ₐ[R] T) (C : WeierstrassCurve.VariableChange T)
    (hC : (originalMarkedPullback R phi).variableChange C = M) :
    phi = originalMarkedClassifier R M := by
  have he := (MarkedPresentation.isEquivalent_iff_exists_variableChange _ _).mpr ⟨C, hC⟩
  have hq : markedPresentationClass (originalMarkedPullback R phi) = markedPresentationClass M :=
    Quotient.sound he
  have h := congrArg (markedPresentationClassifyingEquiv R) hq
  simpa only [originalMarkedPullback_classifier, originalMarkedClassifier] using! h

include M in
theorem originalClassifiedLevel_isUnit (i : UnitDrinfeldLevel R) : IsUnit (i.val : T) := by
  simpa only [map_natCast] using! i.isUnit.map (originalMarkedClassifier R M).toRingHom

local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

local instance classifiedCompatibleFibre_universalThree :
    Etale ((projectiveCommGroupScheme (universalCurve R)).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale (universalCurve R) 3 (coordinateThree_isUnit R)

local instance classifiedCompatibleFibre_universalLevel
    (i : StandardModularDistinguishedCompatible.Level R) :
    Etale ((projectiveCommGroupScheme (universalCurve R)).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale (universalCurve R) i.1.val i.1.isUnit

local instance classifiedCompatibleFibre_inputThree :
    Etale ((projectiveCommGroupScheme M.curve).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale M.curve 3 (isUnit_of_mul_isUnit_left M.unit_condition)

local instance classifiedCompatibleFibre_inputLevel
    (i : StandardModularDistinguishedCompatible.Level R) :
    Etale ((projectiveCommGroupScheme M.curve).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale M.curve i.1.val
    (originalClassifiedLevel_isUnit R M i.1)

local instance classifiedCompatibleFibre_pullbackThree :
    Etale ((projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).torsion 3).hom :=
  projectiveCommGroupScheme_torsion_etale
    (originalMarkedPullback R (originalMarkedClassifier R M)).curve 3
    (isUnit_of_mul_isUnit_left
      (originalMarkedPullback R (originalMarkedClassifier R M)).unit_condition)

local instance classifiedCompatibleFibre_pullbackLevel
    (i : StandardModularDistinguishedCompatible.Level R) :
    Etale ((projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).torsion i.1.val).hom :=
  projectiveCommGroupScheme_torsion_etale
    (originalMarkedPullback R (originalMarkedClassifier R M)).curve i.1.val
    (originalClassifiedLevel_isUnit R M i.1)

/-- An existing level package on the input curve, at the classifier's base coordinate. -/
abbrev ClassifiedLevelPackage (n : ℕ) :=
  LevelModuli.LevelModuliPackageAbs T
    ((projectiveCommGroupScheme M.curve).drinfeldLevelModuliDatum (R := T) n
      (originalMarkedClassifier R M (universalJInvariant R)))

/-- The original finite package after literal coefficient tensor base change. -/
def originalClassifiedPullbackPackage (i : UnitDrinfeldLevel R) :
    LevelModuli.LevelModuliPackageAbs T
      ((projectiveCommGroupScheme
        (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldLevelModuliDatum
          (R := T) i.val (originalMarkedClassifier R M (universalJInvariant R))) := by
  letI : Algebra (CoordinateRing R) T := (originalMarkedClassifier R M).toRingHom.toAlgebra
  exact coefficientDrinfeldTensorPackage (B := T) (universalCurve R) i.val
    (universalJInvariant R) (universalDrinfeldPackage R i)

variable (b : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) 3 T)

/-- The input equation's actual fibre with its original intrinsic basis retained. -/
def classifiedCompatibleFibre (i : StandardModularDistinguishedCompatible.Level R)
    (P3 : ClassifiedLevelPackage R M 3) (Pn : ClassifiedLevelPackage R M i.1.val) : Scheme :=
  (projectiveCommGroupScheme M.curve).DrinfeldCompatibleLevel
    (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 b
    (originalMarkedClassifier R M (universalJInvariant R)) P3 Pn

def classifiedCompatibleFibreStruct (i : StandardModularDistinguishedCompatible.Level R)
    (P3 : ClassifiedLevelPackage R M 3) (Pn : ClassifiedLevelPackage R M i.1.val) :
    classifiedCompatibleFibre R M b i P3 Pn ⟶ Spec (CommRingCat.of T) :=
  (projectiveCommGroupScheme M.curve).drinfeldCompatibleLevelStruct
    (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 b
    (originalMarkedClassifier R M (universalJInvariant R)) P3 Pn

/-- The computed marked change carries the same point to the original pulled-back basis. -/
theorem originalClassifiedChange_drinfeldPoint
    (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection) :
    (originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldPointsEquivOfChange
      M (originalClassifiedChange R M) (originalClassifiedChange_spec R M) 3 T b =
        originalPullbackDrinfeldPoint R (originalMarkedClassifier R M) := by
  obtain ⟨hP, hQ⟩ :=
    (originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldPointsEquivOfChange_marking
      M (originalClassifiedChange R M) (originalClassifiedChange_spec R M) b hfirst hsecond
  obtain ⟨hP', hQ'⟩ := originalPullbackDrinfeldPoint_sections R (originalMarkedClassifier R M)
  exact (projectiveCommGroupScheme
    (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldPoint_ext
      (R := T) 3 (hP.trans hP'.symm) (hQ.trans hQ'.symm)

/-- The coefficient leg uses the original distinguished fibre and actual classifier. -/
def originalClassifiedCoefficientFibreIso (i : StandardModularDistinguishedCompatible.Level R) :
    (projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).DrinfeldCompatibleLevel
        (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2
        (originalPullbackDrinfeldPoint R (originalMarkedClassifier R M))
        (originalMarkedClassifier R M (universalJInvariant R))
        (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
        (originalClassifiedPullbackPackage R M i.1) ≅
      pullback (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) := by
  letI : Algebra (CoordinateRing R) T := (originalMarkedClassifier R M).toRingHom.toAlgebra
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale _ 3 (isUnit_of_mul_isUnit_left M.unit_condition)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion i.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ i.1.val (originalClassifiedLevel_isUnit R M i.1)
  exact coefficientDrinfeldCompatibleLevelBaseChangeIso (B := T) (universalCurve R)
    (by decide : 2 ≤ 3) i.1.two_le i.2 (universalJInvariant R)
    (universalDrinfeldPackage R (StandardModularDistinguishedCompatible.baseLevel R).1)
    (universalDrinfeldPackage R i.1)
    (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (originalClassifiedPullbackPackage R M i.1) (distinguishedDrinfeldPoint R)

@[reassoc] theorem originalClassifiedCoefficientFibreIso_over
    (i : StandardModularDistinguishedCompatible.Level R) :
    (originalClassifiedCoefficientFibreIso R M i).hom ≫
      pullback.snd (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) =
    (projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldCompatibleLevelStruct
        (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2
        (originalPullbackDrinfeldPoint R (originalMarkedClassifier R M))
        (originalMarkedClassifier R M (universalJInvariant R))
        (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
        (originalClassifiedPullbackPackage R M i.1) := by
  letI : Algebra (CoordinateRing R) T := (originalMarkedClassifier R M).toRingHom.toAlgebra
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion 3).hom :=
    projectiveCommGroupScheme_torsion_etale _ 3 (isUnit_of_mul_isUnit_left M.unit_condition)
  letI : Etale ((projectiveCommGroupScheme
      ((universalCurve R).map (algebraMap (CoordinateRing R) T))).torsion i.1.val).hom :=
    projectiveCommGroupScheme_torsion_etale _ i.1.val (originalClassifiedLevel_isUnit R M i.1)
  exact (coefficientDrinfeldCompatibleLevel_isPullback (B := T) (universalCurve R)
    (by decide : 2 ≤ 3) i.1.two_le i.2 (universalJInvariant R)
    (universalDrinfeldPackage R (StandardModularDistinguishedCompatible.baseLevel R).1)
    (universalDrinfeldPackage R i.1)
    (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
    (originalClassifiedPullbackPackage R M i.1) (distinguishedDrinfeldPoint R)).isoPullback_hom_snd

variable (hfirst : b.1.1.1 = M.firstSection) (hsecond : b.1.2.1 = M.secondSection)
variable (i : StandardModularDistinguishedCompatible.Level R)
variable (P3 : ClassifiedLevelPackage R M 3) (Pn : ClassifiedLevelPackage R M i.1.val)

/-- The actual input marked fibre is the base change of the existing modular fibre. -/
def classifiedCompatibleFibreIso :
    classifiedCompatibleFibre R M b i P3 Pn ≅
      pullback (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) :=
  transportClassifiedFibreTarget
    (fun x => (projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).DrinfeldCompatibleLevel
        (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 x
        (originalMarkedClassifier R M (universalJInvariant R))
        (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
        (originalClassifiedPullbackPackage R M i.1))
    (originalClassifiedChange_drinfeldPoint R M b hfirst hsecond)
    ((originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldCompatibleLevelIsoOfChange
      M (originalClassifiedChange R M) (originalClassifiedChange_spec R M)
      (by decide : 2 ≤ 3) i.1.two_le i.2 b
      (originalMarkedClassifier R M (universalJInvariant R))
      (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
      (originalClassifiedPullbackPackage R M i.1) P3 Pn) ≪≫
    originalClassifiedCoefficientFibreIso R M i

/-- The comparison retains the input family's literal base projection. -/
@[reassoc] theorem classifiedCompatibleFibreIso_over :
    (classifiedCompatibleFibreIso R M b hfirst hsecond i P3 Pn).hom ≫
      pullback.snd (StandardModularDistinguishedCompatible.struct R i)
        (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom)) =
      classifiedCompatibleFibreStruct R M b i P3 Pn := by
  unfold classifiedCompatibleFibreIso
  rw [Iso.trans_hom, Category.assoc, originalClassifiedCoefficientFibreIso_over]
  exact transportClassifiedFibreTarget_over
    (fun x => (projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).DrinfeldCompatibleLevel
        (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 x
        (originalMarkedClassifier R M (universalJInvariant R))
        (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
        (originalClassifiedPullbackPackage R M i.1))
    (originalClassifiedChange_drinfeldPoint R M b hfirst hsecond) _
    (fun x => (projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldCompatibleLevelStruct
        (R := T) (by decide : 2 ≤ 3) i.1.two_le i.2 x
        (originalMarkedClassifier R M (universalJInvariant R))
        (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
        (originalClassifiedPullbackPackage R M i.1)) _
    ((originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldCompatibleLevelIsoOfChange_over
      M (originalClassifiedChange R M) (originalClassifiedChange_spec R M)
      (by decide : 2 ≤ 3) i.1.two_le i.2 b
      (originalMarkedClassifier R M (universalJInvariant R))
      (originalClassifiedPullbackPackage R M (StandardModularDistinguishedCompatible.baseLevel R).1)
      (originalClassifiedPullbackPackage R M i.1) P3 Pn)

/-- The resulting map lands in the actual original prescribed-marking fibre. -/
def classifiedCompatibleFibreToOriginal :
    classifiedCompatibleFibre R M b i P3 Pn ⟶ StandardModularDistinguishedCompatible.fibre R i :=
  (classifiedCompatibleFibreIso R M b hfirst hsecond i P3 Pn).hom ≫
    pullback.fst (StandardModularDistinguishedCompatible.struct R i)
      (Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom))

/-- Its base square contains the computed original-ring classifier. -/
@[reassoc] theorem classifiedCompatibleFibreToOriginal_over :
    classifiedCompatibleFibreToOriginal R M b hfirst hsecond i P3 Pn ≫
      StandardModularDistinguishedCompatible.struct R i =
    classifiedCompatibleFibreStruct R M b i P3 Pn ≫
      Spec.map (CommRingCat.ofHom (originalMarkedClassifier R M).toRingHom) := by
  rw [classifiedCompatibleFibreToOriginal, Category.assoc, pullback.condition,
    ← Category.assoc, classifiedCompatibleFibreIso_over]

/-- Starting with only a globally presented elliptic equation and its actual
intrinsic three-basis, every prescribed upper-level fibre has the constructed
comparison with the original modular fibre over its computed classifier. -/
theorem exists_originalIntrinsicCompatibleFibreComparisons
    (W : WeierstrassCurve T) [W.IsElliptic]
    (hu : IsUnit ((3 : T) * W.Δ))
    (bW : (projectiveCommGroupScheme W).DrinfeldPoints (R := T) 3 T) :
    ∃ f g : AffineCoordinateRing W →ₐ[T] T,
      ∃ hL : VasiuFLT.ModularCurve.IsLevelPStructure W 3 (affineCoordinateMarking W f g),
        (affineGroupSection W f).1 = bW.1.1.1 ∧
        (affineGroupSection W g).1 = bW.1.2.1 ∧
        ∀ (j : StandardModularDistinguishedCompatible.Level R)
          (Q3 : ClassifiedLevelPackage R (affineMarkedPresentation W hu f g hL) 3)
          (Qn : ClassifiedLevelPackage R (affineMarkedPresentation W hu f g hL) j.1.val),
          ∃ e : classifiedCompatibleFibre R (affineMarkedPresentation W hu f g hL)
              (affineMarkedDrinfeldPoint W hu f g hL bW) j Q3 Qn ≅
                pullback (StandardModularDistinguishedCompatible.struct R j)
                  (Spec.map (CommRingCat.ofHom
                    (originalMarkedClassifier R (affineMarkedPresentation W hu f g hL)).toRingHom)),
            e.hom ≫ pullback.snd (StandardModularDistinguishedCompatible.struct R j)
                (Spec.map (CommRingCat.ofHom
                  (originalMarkedClassifier R (affineMarkedPresentation W hu f g hL)).toRingHom)) =
              classifiedCompatibleFibreStruct R (affineMarkedPresentation W hu f g hL)
                (affineMarkedDrinfeldPoint W hu f g hL bW) j Q3 Qn := by
  obtain ⟨f, g, hL, hf, hg⟩ :=
    exists_affineCoordinates_of_drinfeldThreePoint W (isUnit_of_mul_isUnit_left hu) bW
  have hfirst' : (affineMarkedDrinfeldPoint W hu f g hL bW).1.1.1 =
      (affineMarkedPresentation W hu f g hL).firstSection := by
    rw [affineMarkedDrinfeldPoint_fst, affineMarkedPresentation_firstSection]
    exact hf.symm
  have hsecond' : (affineMarkedDrinfeldPoint W hu f g hL bW).1.2.1 =
      (affineMarkedPresentation W hu f g hL).secondSection := by
    rw [affineMarkedDrinfeldPoint_snd, affineMarkedPresentation_secondSection]
    exact hg.symm
  refine ⟨f, g, hL, hf, hg, ?_⟩
  intro j Q3 Qn
  exact ⟨classifiedCompatibleFibreIso R (affineMarkedPresentation W hu f g hL)
      (affineMarkedDrinfeldPoint W hu f g hL bW) hfirst' hsecond' j Q3 Qn,
    classifiedCompatibleFibreIso_over R (affineMarkedPresentation W hu f g hL)
      (affineMarkedDrinfeldPoint W hu f g hL bW) hfirst' hsecond' j Q3 Qn⟩

end VasiuICM.StandardModularIntegralLevelThree

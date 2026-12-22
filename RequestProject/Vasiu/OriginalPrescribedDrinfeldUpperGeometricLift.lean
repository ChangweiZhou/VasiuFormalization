import RequestProject.Vasiu.UniversalGeometricCompatibleUpperBasis
import RequestProject.Vasiu.OriginalPrescribedDrinfeldBasisClassifier
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionCompatibility

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Every actual geometric point of an original prescribed level has an
upper point along divisibility with its literal generators recovered under
[j/i]. Both the upper basis and lower-three compatibility are produced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem exists_originalPrescribedDrinfeld_upper_geometricLift
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of D.carrier))
    (hu : u ≫ D.baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) :
    ∃ v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of E.carrier),
      v ≫ E.baseMap =
        Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ∧
      v ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (j.val/i.val) E.first).val =
          u ≫ D.first.val ∧
      v ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ (j.val/i.val) E.second).val =
          u ≫ D.second.val := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let P₀ := schemeHomOverComp u hu D.first
  let Q₀ := schemeHomOverComp u hu D.second
  have hb : G.IsDrinfeldBasisOver i.val g P₀ Q₀ :=
    D.basis.test_natural G D.baseMap g u hu i.val D.first D.second
  have hp₀ : (G.toAnthropicRelativeGroupLaw.nsmul g (i.val/3) P₀).val =
      g ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val]
    change (u ≫ D.first.val) ≫ G.mulByN (i.val/3) = _
    rw [Category.assoc,← G.native_nsmul_val,D.first_lower,← Category.assoc,hu]
  have hq₀ : (G.toAnthropicRelativeGroupLaw.nsmul g (i.val/3) Q₀).val =
      g ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val]
    change (u ≫ D.second.val) ≫ G.mulByN (i.val/3) = _
    rw [Category.assoc,← G.native_nsmul_val,D.second_lower,← Category.assoc,hu]
  obtain ⟨P,Q,hb',hPs,hQs⟩ := universalGeometric_exists_compatible_upper_basis
    R K i.val j.val i.two_le j.two_le hij i.isUnit j.isUnit P₀ Q₀ hb
  have hP := congrArg Subtype.val hPs
  have hQ := congrArg Subtype.val hQs
  have hdiv : j.val/3 = (j.val/i.val)*(i.val/3) :=
    CommGroupSchemeOver.drinfeld_quotient_comp (by decide) hthree hij
  have hp : (G.toAnthropicRelativeGroupLaw.nsmul g (j.val/3) P).val =
      g ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val,hdiv,G.mulByN_mul,← Category.assoc,
      ← G.native_nsmul_val g (j.val/i.val) P,hP]
    simpa only [G.native_nsmul_val] using! hp₀
  have hq : (G.toAnthropicRelativeGroupLaw.nsmul g (j.val/3) Q).val =
      g ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val,hdiv,G.mulByN_mul,← Category.assoc,
      ← G.native_nsmul_val g (j.val/i.val) Q,hQ]
    simpa only [G.native_nsmul_val] using! hq₀
  obtain ⟨v,hv,hvP,hvQ⟩ := exists_originalPrescribedDrinfeld_point_of_basis R K E P Q hb' hp hq
  refine ⟨v,hv,?_,?_⟩
  · rw [G.native_nsmul_val,← Category.assoc,hvP,← G.native_nsmul_val g (j.val/i.val) P,hP]
    rfl
  · rw [G.native_nsmul_val,← Category.assoc,hvQ,← G.native_nsmul_val g (j.val/i.val) Q,hQ]
    rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_originalPrescribedDrinfeld_upper_geometricLift

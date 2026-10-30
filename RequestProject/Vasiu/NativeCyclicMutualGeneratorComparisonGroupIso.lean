import RequestProject.Vasiu.NativeCyclicMutualGeneratorComparisonIso
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientProjectionOverHom
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientSections

/-! The mutual-generator comparison preserves the SAME native group laws
and every original section image, without Noetherian or target-smooth inputs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q P' Q' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P' Q')
variable (a b : ℕ)
variable (hP : schemeHomOverToOverHom P = (schemeHomOverToOverHom P')^a)
variable (hP' : schemeHomOverToOverHom P' = (schemeHomOverToOverHom P)^b)

local instance mutualGeneratorSourceProjectionEtale :
    Etale (nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb).left :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.1
local instance mutualGeneratorSourceProjectionSurjective :
    Surjective (nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb).left :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2

def nativeCyclicMutualGeneratorComparisonGroupIso :
    Grp.mk (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj ≅
      Grp.mk (nativeCyclicQuotientCommGroup W n hu P' Q' hn hb').overObj :=
  (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb)
    (nativeCyclicQuotientCommGroup W n hu P' Q' hn hb')
    (nativeCyclicQuotientProjectionOverHom W n hu P Q hn hb)
    (nativeCyclicQuotientProjectionOverHom W n hu P' Q' hn hb')
    (nativeCyclicMutualGeneratorComparisonIso W n hu P Q P' Q' hn hb hb' a b hP hP')
    (nativeCyclicMutualGeneratorComparisonIso_projection W n hu P Q P' Q' hn hb hb' a b hP hP')

theorem nativeCyclicMutualGeneratorComparisonGroupIso_hom_left :
    (nativeCyclicMutualGeneratorComparisonGroupIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom.hom.hom.left =
      (nativeCyclicMutualGeneratorComparisonIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom :=
  (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso_hom_left _ _ _ _ _ _

@[reassoc] theorem nativeCyclicMutualGeneratorComparisonGroupIso_projection :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      (nativeCyclicMutualGeneratorComparisonGroupIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom.hom.hom.left =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb' := by
  rw [nativeCyclicMutualGeneratorComparisonGroupIso_hom_left,
    nativeCyclicMutualGeneratorComparisonIso_projection]

theorem nativeCyclicMutualGeneratorComparisonGroupIso_sectionImage
    (A : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom) :
    (nativeCyclicQuotientSectionImage W n hu P Q hn hb A).val ≫
      (nativeCyclicMutualGeneratorComparisonGroupIso W n hu P Q P' Q' hn hb hb' a b hP hP').hom.hom.hom.left =
      (nativeCyclicQuotientSectionImage W n hu P' Q' hn hb' A).val := by
  change (A.val ≫ nativeCyclicGluedQuotientProjection W n hu P Q hn hb) ≫ _ =
    A.val ≫ nativeCyclicGluedQuotientProjection W n hu P' Q' hn hb'
  rw [Category.assoc,nativeCyclicMutualGeneratorComparisonGroupIso_projection]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicMutualGeneratorComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicMutualGeneratorComparisonGroupIso_sectionImage

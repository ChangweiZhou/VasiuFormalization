import RequestProject.Vasiu.DrinfeldUpperTriangularGeneratorPowers
import RequestProject.Vasiu.IntrinsicDrinfeldBasisMatrix
import RequestProject.Vasiu.NativeCyclicMutualGeneratorComparisonGroupIso

/-! A genuine residual upper-triangular reindexing preserves the actual
cyclic quotient, including its existing native group law and all section
images. This finite reindexing theorem does not assert an adelic action. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)
variable (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) (hA : A.val 1 0 = 0)

local instance upperTriangularNativeSourceSeparated :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  change IsSeparated (structureMorphism W)
  infer_instance

local notation "G" => projectiveCommGroupScheme W
local notation "P'" => CommGroupSchemeOver.matrixFirstSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val
local notation "Q'" => CommGroupSchemeOver.matrixSecondSection (projectiveCommGroupScheme W) (𝟙 _) P Q A.val

include hn hb hA in
theorem nativeCyclicUpperTriangular_generator_powers :
    schemeHomOverToOverHom P = (schemeHomOverToOverHom P') ^ (A.inv 0 0).val ∧
    schemeHomOverToOverHom P' = (schemeHomOverToOverHom P) ^ (A.val 0 0).val := by
  have ht := hb.generators_pow_eq_one G (𝟙 _) hn
  exact (projectiveCommGroupScheme W).upperTriangular_matrix_generator_powers (𝟙 _) P Q hn ht.1 ht.2 A hA

def nativeCyclicUpperTriangularReindexGroupIso :
    Grp.mk (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj ≅
      Grp.mk (nativeCyclicQuotientCommGroup W n hu P' Q' hn (hb.matrix (projectiveCommGroupScheme W) hn A)).overObj :=
  nativeCyclicMutualGeneratorComparisonGroupIso W n hu P Q P' Q' hn hb (hb.matrix (projectiveCommGroupScheme W) hn A)
    (A.inv 0 0).val (A.val 0 0).val
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).1
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).2

@[reassoc] theorem nativeCyclicUpperTriangularReindexGroupIso_projection :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      (nativeCyclicUpperTriangularReindexGroupIso W n hu P Q hn hb A hA).hom.hom.hom.left =
      nativeCyclicGluedQuotientProjection W n hu P' Q' hn (hb.matrix (projectiveCommGroupScheme W) hn A) :=
  nativeCyclicMutualGeneratorComparisonGroupIso_projection W n hu P Q P' Q' hn hb
    (hb.matrix (projectiveCommGroupScheme W) hn A) (A.inv 0 0).val (A.val 0 0).val
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).1
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).2

theorem nativeCyclicUpperTriangularReindexGroupIso_sectionImage
    (U : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom) :
    (nativeCyclicQuotientSectionImage W n hu P Q hn hb U).val ≫
      (nativeCyclicUpperTriangularReindexGroupIso W n hu P Q hn hb A hA).hom.hom.hom.left =
      (nativeCyclicQuotientSectionImage W n hu P' Q' hn (hb.matrix (projectiveCommGroupScheme W) hn A) U).val :=
  nativeCyclicMutualGeneratorComparisonGroupIso_sectionImage W n hu P Q P' Q' hn hb
    (hb.matrix (projectiveCommGroupScheme W) hn A) (A.inv 0 0).val (A.val 0 0).val
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).1
    (nativeCyclicUpperTriangular_generator_powers W n P Q hn hb A hA).2 U

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperTriangularReindexGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicUpperTriangularReindexGroupIso_sectionImage

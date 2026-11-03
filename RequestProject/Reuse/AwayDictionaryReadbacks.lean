import RequestProject.Reuse.AwayDictionaryFamily
import RequestProject.Reuse.NativeOpenBasicChart

noncomputable section
universe u
namespace VasiuICM

section Direct
variable (R : Type u) [CommRing R] (S : Submonoid R)
variable (x a : Localization S)

theorem localizationAway_direct_carrier :
    Localization.Away x = awayDictionaryCarrier
      (OreLocalization.instCommSemiring (R := R) (S := S)) x := by rfl

theorem localizationAway_direct_mul :
    HEq (inferInstance : Mul (Localization.Away x))
      (awayDictionaryMul (OreLocalization.instCommSemiring (R := R) (S := S)) x) := by rfl

theorem localizationAway_direct_add :
    HEq (inferInstance : Add (Localization.Away x))
      (awayDictionaryAdd (OreLocalization.instCommSemiring (R := R) (S := S)) x) := by rfl

theorem localizationAway_direct_image :
    HEq (algebraMap (Localization S) (Localization.Away x) a)
      (awayDictionaryImage (OreLocalization.instCommSemiring (R := R) (S := S)) x a) := by rfl
end Direct

section Bundled
variable (A : CommRingCat.{u}) (x a : A)

theorem localizationAway_bundled_carrier :
    Localization.Away x = awayDictionaryCarrier (inferInstance : CommSemiring A) x := by rfl

theorem localizationAway_bundled_mul :
    HEq (inferInstance : Mul (Localization.Away x))
      (awayDictionaryMul (inferInstance : CommSemiring A) x) := by rfl

theorem localizationAway_bundled_add :
    HEq (inferInstance : Add (Localization.Away x))
      (awayDictionaryAdd (inferInstance : CommSemiring A) x) := by rfl

theorem localizationAway_bundled_image :
    HEq (algebraMap A (Localization.Away x) a)
      (awayDictionaryImage (inferInstance : CommSemiring A) x a) := by rfl
end Bundled
end VasiuICM
#print axioms VasiuICM.localizationAway_direct_carrier
#print axioms VasiuICM.localizationAway_direct_mul
#print axioms VasiuICM.localizationAway_direct_add
#print axioms VasiuICM.localizationAway_direct_image
#print axioms VasiuICM.localizationAway_bundled_carrier
#print axioms VasiuICM.localizationAway_bundled_mul
#print axioms VasiuICM.localizationAway_bundled_add
#print axioms VasiuICM.localizationAway_bundled_image

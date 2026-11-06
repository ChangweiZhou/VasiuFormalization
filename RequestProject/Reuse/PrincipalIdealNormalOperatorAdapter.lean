import RequestProject.Reuse.PrincipalNormalOperators
import RequestProject.Reuse.IdealNormalCoordinatePreimage
import RequestProject.Reuse.IdealNormalSubmoduleOperators
import RequestProject.Reuse.PrincipalIdealDivision
import Mathlib.Algebra.Module.Submodule.Equiv

/-! UNCOMPILED faithful adapter: identical ambient carrier and original operators.
No regularity, finite-index, domain or group-association assumption. -/
noncomputable section
namespace VasiuICM
universe uA uL uT
variable (A : Type uA) [CommRing A] (l : Type uL) (t : Type uT) (E : A)

theorem principalNormalMap_range_eq_idealNormal :
    LinearMap.range (principalNormalMap A (l → A) (t → A) E) =
      LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) := by
  ext v
  rw [principalNormalMap_mem_range, idealNormalInclusion_mem_iff]
  constructor
  · rintro ⟨w, hw⟩ j
    apply Ideal.mem_span_singleton.mpr
    exact ⟨w j, (congrFun hw j).symm⟩
  · intro hv
    have h : ∀ j, ∃ a : A, E * a = v.2 j := by
      intro j
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (hv j)
      exact ⟨a, ha.symm⟩
    classical
    exact ⟨fun j => Classical.choose (h j), funext fun j => Classical.choose_spec (h j)⟩

def principalIdealNormalHodgeEquiv :
    LinearMap.range (principalNormalMap A (l → A) (t → A) E) ≃ₗ[A]
      LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) :=
  LinearEquiv.ofEq _ _ (principalNormalMap_range_eq_idealNormal A l t E)

theorem principalIdealNormalHodgeEquiv_coe
    (q : LinearMap.range (principalNormalMap A (l → A) (t → A) E)) :
    (principalIdealNormalHodgeEquiv A l t E q).val = q.val := rfl

variable (σ : A →+* A)
  (δ : Ideal.span {E} →ₛₗ[σ] A)
  (D0 : LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) →ₛₗ[σ]
    ((l → A) × (t → A)))
  (F0 : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
  (hδ : δ (principalIdealGenerator A E) = 1)
  (hact : ∀ (a : Ideal.span {E}) (v : (l → A) × (t → A)),
    D0 (idealNormalSubmoduleScalarElement A (Ideal.span {E}) l t a v) = δ a • F0 v)
  (hD : Submodule.span A (Set.range D0) = ⊤)

def principalOperatorsOfIdealNormal : PrincipalNormalOperators A (l → A) (t → A) E σ where
  frobenius := F0
  divided := D0.comp (principalIdealNormalHodgeEquiv A l t E).toLinearMap
  ideal_action := by
    intro b v
    have hs : principalIdealNormalHodgeEquiv A l t E
        (principalNormalIdealSMul A (l → A) (t → A) E b v) =
        idealNormalSubmoduleScalarElement A (Ideal.span {E}) l t
          (b • principalIdealGenerator A E) v := by
      apply Subtype.ext
      change (E * b) • v = (b * E) • v
      rw [mul_comm E b]
    change D0 (principalIdealNormalHodgeEquiv A l t E
      (principalNormalIdealSMul A (l → A) (t → A) E b v)) = σ b • F0 v
    rw [hs, hact, LinearMap.map_smulₛₗ, hδ, smul_eq_mul, mul_one]
  image_span := by
    have hr : Set.range (D0.comp (principalIdealNormalHodgeEquiv A l t E).toLinearMap) =
        Set.range D0 := by
      ext v
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨principalIdealNormalHodgeEquiv A l t E q, rfl⟩
      · rintro ⟨q, rfl⟩
        obtain ⟨p, rfl⟩ := (principalIdealNormalHodgeEquiv A l t E).surjective q
        exact ⟨p, rfl⟩
    rw [hr]
    exact hD

theorem principalOperatorsOfIdealNormal_frobenius :
    (principalOperatorsOfIdealNormal A l t E σ δ D0 F0 hδ hact hD).frobenius = F0 := rfl

theorem principalOperatorsOfIdealNormal_divided
    (q : LinearMap.range (principalNormalMap A (l → A) (t → A) E)) :
    (principalOperatorsOfIdealNormal A l t E σ δ D0 F0 hδ hact hD).divided q =
      D0 (principalIdealNormalHodgeEquiv A l t E q) := rfl

end VasiuICM

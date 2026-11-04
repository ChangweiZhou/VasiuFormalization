import RequestProject.Reuse.PrincipalIdealNormalOperatorAdapter
noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (l t : Type*) (E : A)
example : LinearMap.range (principalNormalMap A (l → A) (t → A) E) =
    LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) :=
  principalNormalMap_range_eq_idealNormal A l t E
example : LinearMap.range (principalNormalMap A (l → A) (t → A) E) ≃ₗ[A]
    LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) :=
  principalIdealNormalHodgeEquiv A l t E
example (q : LinearMap.range (principalNormalMap A (l → A) (t → A) E)) :
    (principalIdealNormalHodgeEquiv A l t E q).val = q.val :=
  principalIdealNormalHodgeEquiv_coe A l t E q
variable (σ : A →+* A)
  (δ : Ideal.span {E} →ₛₗ[σ] A)
  (D0 : LinearMap.range (idealNormalInclusion A (Ideal.span {E}) l t) →ₛₗ[σ]
    ((l → A) × (t → A)))
  (F0 : ((l → A) × (t → A)) →ₛₗ[σ] ((l → A) × (t → A)))
  (hδ : δ (principalIdealGenerator A E) = 1)
  (hact : ∀ (a : Ideal.span {E}) (v : (l → A) × (t → A)),
    D0 (idealNormalSubmoduleScalarElement A (Ideal.span {E}) l t a v) = δ a • F0 v)
  (hD : Submodule.span A (Set.range D0) = ⊤)

example : PrincipalNormalOperators A (l → A) (t → A) E σ :=
  principalOperatorsOfIdealNormal A l t E σ δ D0 F0 hδ hact hD
example : (principalOperatorsOfIdealNormal A l t E σ δ D0 F0 hδ hact hD).frobenius = F0 :=
  principalOperatorsOfIdealNormal_frobenius A l t E σ δ D0 F0 hδ hact hD
example (q : LinearMap.range (principalNormalMap A (l → A) (t → A) E)) :
    (principalOperatorsOfIdealNormal A l t E σ δ D0 F0 hδ hact hD).divided q =
      D0 (principalIdealNormalHodgeEquiv A l t E q) :=
  principalOperatorsOfIdealNormal_divided A l t E σ δ D0 F0 hδ hact hD q
end VasiuICM

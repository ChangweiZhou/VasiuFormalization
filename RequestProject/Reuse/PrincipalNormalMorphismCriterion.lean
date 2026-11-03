import RequestProject.Reuse.PrincipalNormalBlockMaps

noncomputable section
namespace VasiuICM
variable (A L T L' T' : Type*) [CommRing A]
  [AddCommGroup L] [Module A L] [AddCommGroup T] [Module A T]
  [AddCommGroup L'] [Module A L'] [AddCommGroup T'] [Module A T']
  (E : A) (σ : A →+* A) (hE : IsSMulRegular T E) (hE' : IsSMulRegular T' E)
  (a : L →ₗ[A] L') (b : T →ₗ[A] L') (c : L →ₗ[A] T') (d : T →ₗ[A] T')
  (O : PrincipalNormalOperators A L T E σ) (O' : PrincipalNormalOperators A L' T' E σ)

theorem principalNormalBlock_divided_iff :
    (∀ q, principalNormalBlockMap A L T L' T' E a b c d (O.divided q) =
      O'.divided (principalNormalBlockRestriction A L T L' T' E a b c d q)) ↔
    (∀ z, principalNormalBlockMap A L T L' T' E a b c d
      (principalNormalRepresentation A L T E σ hE O z) =
      principalNormalRepresentation A L' T' E σ hE' O'
        (principalNormalBlockCoordinateMap A L T L' T' E a b c d z)) := by
  constructor
  · intro h z
    have hz := h (principalNormalCoordinateEquiv A L T E hE z)
    rw [principalNormalBlockRestriction_coordinate A L T L' T' E a b c d hE hE'] at hz
    exact hz
  · intro h q
    obtain ⟨z,rfl⟩ := (principalNormalCoordinateEquiv A L T E hE).surjective q
    rw [principalNormalBlockRestriction_coordinate A L T L' T' E a b c d hE hE']
    exact h z

theorem principalNormalBlockRestriction_ideal_one (z : L × T) :
    principalNormalBlockRestriction A L T L' T' E a b c d
      (principalNormalIdealSMul A L T E 1 z) =
    principalNormalIdealSMul A L' T' E 1
      (principalNormalBlockMap A L T L' T' E a b c d z) := by
  apply Subtype.ext
  change principalNormalBlockMap A L T L' T' E a b c d ((E*1) • z) =
    (E*1) • principalNormalBlockMap A L T L' T' E a b c d z
  exact (principalNormalBlockMap A L T L' T' E a b c d).map_smul (E*1) z

theorem principalNormalBlock_frobenius_of_divided
    (h : ∀ q, principalNormalBlockMap A L T L' T' E a b c d (O.divided q) =
      O'.divided (principalNormalBlockRestriction A L T L' T' E a b c d q))
    (z : L × T) :
    principalNormalBlockMap A L T L' T' E a b c d (O.frobenius z) =
      O'.frobenius (principalNormalBlockMap A L T L' T' E a b c d z) := by
  have hz := h (principalNormalIdealSMul A L T E 1 z)
  rw [principalNormalBlockRestriction_ideal_one A L T L' T' E a b c d] at hz
  rw [O.ideal_action, O'.ideal_action, map_one, one_smul, one_smul] at hz
  exact hz

end VasiuICM

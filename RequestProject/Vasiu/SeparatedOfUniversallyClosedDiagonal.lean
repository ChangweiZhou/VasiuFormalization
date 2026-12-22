import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! A bounded native diagonal criterion and its fpqc closed-relation receiver.
Universal closedness is explicit until the actual quotient relation produces it.
No topological closed-relation-only substitute for a scheme pullback is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S)

theorem isSeparated_of_universallyClosed_diagonal
    [UniversallyClosed (pullback.diagonal f)] : IsSeparated f := by
  let d := pullback.diagonal f
  have hd : LocallyOfFiniteType (d ≫ pullback.fst f f) := by
    simpa only [d, pullback.diagonal_fst] using!
      (inferInstance : LocallyOfFiniteType (𝟙 X))
  letI : LocallyOfFiniteType (d ≫ pullback.fst f f) := hd
  letI : LocallyOfFiniteType d := locallyOfFiniteType_of_comp d (pullback.fst f f)
  letI : IsProper d := {}
  have hclosed : IsClosedImmersion d :=
    (IsClosedImmersion.iff_isProper_and_mono d).mpr ⟨inferInstance, inferInstance⟩
  exact ⟨hclosed⟩

theorem isSeparated_of_fpqc_closed_diagonal_relation
    {T A : Scheme.{u}} (c : T ⟶ pullback f f)
    [Surjective c] [Flat c] [QuasiCompact c]
    (r : A ⟶ T) (s : A ⟶ X)
    (hsq : IsPullback r s c (pullback.diagonal f))
    [IsClosedImmersion r] : IsSeparated f := by
  letI : UniversallyClosed (pullback.diagonal f) :=
    MorphismProperty.of_isPullback_of_descendsAlong
      (P := @UniversallyClosed) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      hsq ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ inferInstance
  exact isSeparated_of_universallyClosed_diagonal f

end VasiuICM
#print axioms VasiuICM.isSeparated_of_universallyClosed_diagonal
#print axioms VasiuICM.isSeparated_of_fpqc_closed_diagonal_relation

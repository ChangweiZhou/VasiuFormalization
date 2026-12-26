import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Finite, unramified and universally injective morphisms are closed immersions

Step (1) of Deligne's proof of [De1, 1.15], used for Va3 3.2.14: once the comparison map of
Shimura varieties is finite and unramified, a closed immersion follows from injectivity
(universal injectivity). The diagonal of an unramified morphism locally of finite type is an open
immersion, of a universally injective one surjective, so it is an isomorphism and the morphism is a
monomorphism; a finite monomorphism is a closed immersion.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

theorem isIso_diagonal_of_formallyUnramified_of_universallyInjective {X Y : Scheme} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] [UniversallyInjective f] :
    IsIso (pullback.diagonal f) := by
  have hs : Surjective (pullback.diagonal f) := (UniversallyInjective.iff_diagonal f).mp inferInstance
  exact (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hs⟩

theorem mono_of_formallyUnramified_of_universallyInjective {X Y : Scheme} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] [UniversallyInjective f] : Mono f :=
  (pullback.isIso_diagonal_iff f).mp
    (isIso_diagonal_of_formallyUnramified_of_universallyInjective f)

/-- [De1, 1.15], step (1): a finite, unramified, universally injective morphism of schemes is a
closed immersion. -/
theorem isClosedImmersion_of_isFinite_of_formallyUnramified_of_universallyInjective
    {X Y : Scheme} (f : X ⟶ Y) [IsFinite f] [FormallyUnramified f] [UniversallyInjective f] :
    IsClosedImmersion f :=
  (IsClosedImmersion.iff_isFinite_and_mono f).mpr
    ⟨inferInstance, mono_of_formallyUnramified_of_universallyInjective f⟩

end AlgebraicGeometry

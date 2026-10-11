import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-! # Exact literal restriction of module sheaves

For an open immersion, literal restriction commutes with limits on underlying
abelian presheaves and is a left adjoint. Consequently it preserves finite
limits and colimits. These are the exactness
instances needed to transport the actual derived Ext groups.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]

instance restrictFunctor_additive : (restrictFunctor j).Additive where
  map_add := by intros; rfl

instance restrictFunctor_preservesFiniteLimits : PreservesFiniteLimits (restrictFunctor j) := by
  letI : ReflectsLimits (toPresheaf X) := reflectsLimits_of_reflectsIsomorphisms
  letI : PreservesFiniteLimits
      ((Functor.whiskeringLeft X.Opensᵒᵖ Y.Opensᵒᵖ AddCommGrpCat.{u}).obj
        j.opensFunctor.op) :=
    ⟨fun J _ _ => whiskeringLeft_preservesLimitsOfShape J j.opensFunctor.op⟩
  letI : PreservesFiniteLimits (restrictFunctor j ⋙ toPresheaf X) := by
    change PreservesFiniteLimits (toPresheaf Y ⋙
      (Functor.whiskeringLeft X.Opensᵒᵖ Y.Opensᵒᵖ AddCommGrpCat.{u}).obj j.opensFunctor.op)
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_reflects_of_preserves (restrictFunctor j) (toPresheaf X)

/-- Literal restriction preserves every short exact module-sheaf sequence. -/
theorem shortExact_restrict {S : ShortComplex Y.Modules} (hS : S.ShortExact) :
    (S.map (restrictFunctor j)).ShortExact :=
  hS.map_of_exact (restrictFunctor j)

end AlgebraicGeometry.Scheme.Modules

#print axioms AlgebraicGeometry.Scheme.Modules.restrictFunctor_preservesFiniteLimits
#print axioms AlgebraicGeometry.Scheme.Modules.shortExact_restrict

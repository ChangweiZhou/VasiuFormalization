import RequestProject.Reuse.RootsOfUnityTailNativePowerKernel
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-! The exact native-power kernel square in the original tail functor category. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Native identity sections form a natural transformation on the existing tail. -/
def rootsUnityTailNativeUnit (p : ℕ) [NeZero p] (r : ℕ) :
    𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⟶
      rootsUnityPrimePowerTailDiagram R p r where
  app k := η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X]
  naturality := by
    intro a b f
    let g : (rootsUnityCommGroupSheaf R (p ^ (r + a))).X ⟶
        (rootsUnityCommGroupSheaf R (p ^ (r + b))).X :=
      (rootsUnityPrimePowerTailDiagram R p r).map f
    haveI : IsMonHom g :=
      ((rootsUnityPrimePowerSheafDiagram R p).map ((rootsUnityNatTail r).map f)).hom.hom.isMonHom_hom
    change 𝟙 _ ≫ η[(rootsUnityCommGroupSheaf R (p ^ (r + b))).X] =
      η[(rootsUnityCommGroupSheaf R (p ^ (r + a))).X] ≫ g
    rw [Category.id_comp]
    exact (IsMonHom.one_hom g).symm

/-- The identity-section component is literally the original native group unit. -/
theorem rootsUnityTailNativeUnit_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityTailNativeUnit R p r).app k =
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] := rfl

/-- The chosen functor-category terminal map has the original native terminal component. -/
theorem rootsUnityTailKernel_toUnit_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)).app k =
      toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X :=
  isTerminalTensorUnit.hom_ext _ _

/-- The literal constant-to-tail inclusion and native power give a commutative square. -/
theorem rootsUnityTailKernel_square (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerConstantToTail R p r ≫ rootsUnityTailNativePower R p r =
      toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) ≫
        rootsUnityTailNativeUnit R p r := by
  apply NatTrans.ext
  funext k
  change (rootsUnityPrimePowerConstantToTail R p r).app k ≫
      (rootsUnityTailNativePower R p r).app k =
    (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)).app k ≫
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X]
  rw [rootsUnityTailKernel_toUnit_app]
  exact (rootsUnityTailNativePower_component_isPullback R p r k).w

/-- The same square is limiting in the functor category, without replacing its kernel object. -/
theorem rootsUnityTailKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (rootsUnityPrimePowerConstantToTail R p r)
      (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X))
      (rootsUnityTailNativePower R p r) (rootsUnityTailNativeUnit R p r) := by
  let c := PullbackCone.mk (rootsUnityPrimePowerConstantToTail R p r)
    (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X))
    (rootsUnityTailKernel_square R p r)
  apply IsPullback.of_isLimit (c := c)
  apply evaluationJointlyReflectsLimits
  intro k
  apply (PullbackCone.isLimitMapConeEquiv c ((evaluation ℕ
    (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).obj k)).2
  change IsLimit (PullbackCone.mk ((rootsUnityPrimePowerConstantToTail R p r).app k)
    ((toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)).app k) _)
  simpa only [rootsUnityTailKernel_toUnit_app] using!
    (rootsUnityTailNativePower_component_isPullback R p r k).isLimit
end VasiuICM

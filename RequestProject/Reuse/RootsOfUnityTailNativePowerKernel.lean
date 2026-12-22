import RequestProject.Reuse.RootsOfUnityNativePowerKernel
import RequestProject.Reuse.RootsOfUnityColimitTailComparison

/-! Native finite-power kernel components and coherent native powers on the actual prime-power tail. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

private theorem rootsUnity_nativeKernel_transport (N m n : ℕ)
    [NeZero N] [NeZero m] [NeZero n] (hN : N = m * n) (hdiv : m ∣ N) :
    IsPullback
      ((rootsUnityLeftExactSheafification R).1.map (rootsUnityInclusionOver R hdiv))
      (toUnit (rootsUnityCommGroupSheaf R m).X)
      ((𝟙 (rootsUnityCommGroupSheaf R N).X) ^ m)
      η[(rootsUnityCommGroupSheaf R N).X] := by
  subst N
  exact rootsUnityNativePowerKernel_isPullback R m n

/-- Every actual tail component has the literal constant-stage arrow as its native-power kernel. -/
theorem rootsUnityTailNativePowerKernel_component (p : ℕ) [NeZero p] (r k : ℕ) :
    IsPullback ((rootsUnityPrimePowerConstantToTail R p r).app k)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r))
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] := by
  rw [rootsUnityPrimePowerConstantToTail_app]
  exact rootsUnity_nativeKernel_transport R (p ^ (r + k)) (p ^ r) (p ^ k)
    (pow_add p r k) (Nat.pow_dvd_pow p (Nat.le_add_right r k))

/-- The native p^r powers form a natural endomorphism of the existing tail diagram. -/
def rootsUnityTailNativePower (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerTailDiagram R p r ⟶ rootsUnityPrimePowerTailDiagram R p r where
  app k := (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r)
  naturality := by
    intro a b f
    let g : (rootsUnityCommGroupSheaf R (p ^ (r + a))).X ⟶
        (rootsUnityCommGroupSheaf R (p ^ (r + b))).X :=
      (rootsUnityPrimePowerTailDiagram R p r).map f
    haveI : IsMonHom g :=
      ((rootsUnityPrimePowerSheafDiagram R p).map ((rootsUnityNatTail r).map f)).hom.hom.isMonHom_hom
    change g ≫ ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + b))).X) ^ (p ^ r)) =
      ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + a))).X) ^ (p ^ r)) ≫ g
    have hc : g ≫ ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + b))).X) ^ (p ^ r)) = g ^ (p ^ r) := by
      simpa only [Category.comp_id] using!
        (MonObj.comp_pow (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + b))).X) (p ^ r) g)
    have hp : ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + a))).X) ^ (p ^ r)) ≫ g = g ^ (p ^ r) := by
      simpa only [Category.id_comp] using!
        (MonObj.pow_comp
          (M := (rootsUnityCommGroupSheaf R (p ^ (r + a))).X)
          (N := (rootsUnityCommGroupSheaf R (p ^ (r + b))).X) (𝟙 _) (p ^ r) g)
    exact hc.trans hp.symm

/-- The coherent endomorphism has exactly the original native power as each component. -/
theorem rootsUnityTailNativePower_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityTailNativePower R p r).app k =
      (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r) := rfl

/-- The component pullback uses the same coherent endomorphism, without another action choice. -/
theorem rootsUnityTailNativePower_component_isPullback (p : ℕ) [NeZero p] (r k : ℕ) :
    IsPullback ((rootsUnityPrimePowerConstantToTail R p r).app k)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((rootsUnityTailNativePower R p r).app k)
      η[(rootsUnityCommGroupSheaf R (p ^ (r + k))).X] :=
  rootsUnityTailNativePowerKernel_component R p r k
end VasiuICM

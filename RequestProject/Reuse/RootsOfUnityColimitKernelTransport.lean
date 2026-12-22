import RequestProject.Reuse.RootsOfUnityTailKernelDiagram
import RequestProject.Reuse.RootsOfUnityColimitStageHom

/-! Left-exact colimit transport of the exact tail kernel square and native power/unit comparisons. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The actual colimit functor preserves the exact original tail kernel square. -/
theorem rootsUnityColimitTailKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (colim.map (rootsUnityPrimePowerConstantToTail R p r))
      (colim.map (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)))
      (colim.map (rootsUnityTailNativePower R p r))
      (colim.map (rootsUnityTailNativeUnit R p r)) := by
  let F := (rootsUnityNatSheafColimitLeftExact R).1
  letI : PreservesFiniteLimits F := (rootsUnityNatSheafColimitLeftExact R).2
  exact F.map_isPullback (rootsUnityTailKernel_isPullback R p r)

/-- Under the actual tail comparison, colimit power is the native power on the original group. -/
theorem rootsUnityColimitTailPower_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityTailNativePower R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityPrimePowerTailColimitIso R p r).hom ≫
        (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r) := by
  apply colimit.hom_ext
  intro k
  rw [← Category.assoc, colimit.ι_map, Category.assoc,
    rootsUnityPrimePowerTailColimitIso_stage]
  rw [← Category.assoc, rootsUnityPrimePowerTailColimitIso_stage]
  let i : (rootsUnityCommGroupSheaf R (p ^ (r + k))).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p (r + k)
  haveI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p (r + k)
  change ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r)) ≫ i =
    i ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r))
  have hp : ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + k))).X) ^ (p ^ r)) ≫ i = i ^ (p ^ r) := by
    simpa only [Category.id_comp] using!
      (MonObj.pow_comp (M := (rootsUnityCommGroupSheaf R (p ^ (r + k))).X)
        (N := (rootsUnityPrimePowerColimitCommGroup R p).X) (𝟙 _) (p ^ r) i)
  have hc : i ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) = i ^ (p ^ r) := by
    simpa only [Category.comp_id] using!
      (MonObj.comp_pow (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) (p ^ r) i)
  exact hp.trans hc.symm

/-- The transported identity section matches the native unit through the actual terminal comparison. -/
theorem rootsUnityColimitTailUnit_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityTailNativeUnit R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityNatColimitUnitIso R).hom ≫
        η[(rootsUnityPrimePowerColimitCommGroup R p).X] := by
  apply colimit.hom_ext
  intro k
  rw [← Category.assoc, colimit.ι_map, Category.assoc,
    rootsUnityPrimePowerTailColimitIso_stage]
  rw [← Category.assoc, rootsUnityNatColimitUnitIso_stage, Category.id_comp]
  let i : (rootsUnityCommGroupSheaf R (p ^ (r + k))).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p (r + k)
  haveI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p (r + k)
  exact IsMonHom.one_hom i

/-- The terminal edge of the transported square is the native terminal map after comparison. -/
theorem rootsUnityColimitTailKernel_terminal (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (toUnit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)) ≫
        (rootsUnityNatColimitUnitIso R).hom =
      toUnit (colimit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)) :=
  isTerminalTensorUnit.hom_ext _ _
end VasiuICM

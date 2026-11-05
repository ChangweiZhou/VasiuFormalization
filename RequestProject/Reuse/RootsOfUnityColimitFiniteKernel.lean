import RequestProject.Reuse.RootsOfUnityColimitKernelTransport

/-! Literal finite-stage kernels of native prime-power multiplication on the actual sheaf colimit. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The colimit of the actual constant finite-stage diagram is the original finite-stage sheaf. -/
def rootsUnityConstantStageColimitIso (p : ℕ) [NeZero p] (r : ℕ) :
    colimit ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) ≅
      (rootsUnityCommGroupSheaf R (p ^ r)).X :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _)
    (isColimitConstCocone ℕ (rootsUnityCommGroupSheaf R (p ^ r)).X)

/-- Every constant-stage inclusion has the literal identity readback under this comparison. -/
theorem rootsUnityConstantStageColimitIso_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        (rootsUnityConstantStageColimitIso R p r).hom = 𝟙 _ :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _)
    (isColimitConstCocone ℕ (rootsUnityCommGroupSheaf R (p ^ r)).X) k

/-- The compared upper arrow is exactly the original canonical finite-stage inclusion. -/
theorem rootsUnityColimitKernel_inclusion_native (p : ℕ) [NeZero p] (r : ℕ) :
    colim.map (rootsUnityPrimePowerConstantToTail R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      (rootsUnityConstantStageColimitIso R p r).hom ≫ rootsUnityPrimePowerColimitι R p r := by
  apply colimit.hom_ext
  intro k
  rw [rootsUnityPrimePowerConstantToTail_colimit_stage, ← Category.assoc,
    rootsUnityConstantStageColimitIso_stage, Category.id_comp]

/-- The original finite stage is the actual pullback of native p^r multiplication over identity. -/
theorem rootsUnityColimitFiniteKernel_isPullback (p : ℕ) [NeZero p] (r : ℕ) :
    IsPullback (rootsUnityPrimePowerColimitι R p r)
      (toUnit (rootsUnityCommGroupSheaf R (p ^ r)).X)
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r))
      η[(rootsUnityPrimePowerColimitCommGroup R p).X] := by
  exact (rootsUnityColimitTailKernel_isPullback R p r).of_iso
    (rootsUnityConstantStageColimitIso R p r)
    (rootsUnityPrimePowerTailColimitIso R p r)
    (rootsUnityNatColimitUnitIso R)
    (rootsUnityPrimePowerTailColimitIso R p r)
    (rootsUnityColimitKernel_inclusion_native R p r)
    (isTerminalTensorUnit.hom_ext _ _)
    (rootsUnityColimitTailPower_native R p r)
    (rootsUnityColimitTailUnit_native R p r)

/-- All native p^r-killed sheaf-valued points lift uniquely through the same finite-stage inclusion. -/
theorem rootsUnityColimitFiniteKernel_existsUnique_lift (p : ℕ) [NeZero p] (r : ℕ)
    (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
    (a : T ⟶ (rootsUnityPrimePowerColimitCommGroup R p).X)
    (ha : a ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) = 1) :
    ∃! l : T ⟶ (rootsUnityCommGroupSheaf R (p ^ r)).X,
      l ≫ rootsUnityPrimePowerColimitι R p r = a := by
  let h := rootsUnityColimitFiniteKernel_isPullback R p r
  have hc : a ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) =
      toUnit T ≫ η[(rootsUnityPrimePowerColimitCommGroup R p).X] := ha
  refine ⟨h.lift a (toUnit T) hc, h.lift_fst a (toUnit T) hc, ?_⟩
  intro l hl
  apply h.hom_ext
  · exact hl.trans (h.lift_fst a (toUnit T) hc).symm
  · exact isTerminalTensorUnit.hom_ext _ _
end VasiuICM

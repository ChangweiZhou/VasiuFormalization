import RequestProject.Reuse.RootsOfUnityColimitTailComparison
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono

/-! Monicity of the literal stage inclusions into the actual prime-power sheaf colimit. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Every component of the fixed-stage-to-tail map is mono by actual closed-immersion geometry. -/
theorem rootsUnityPrimePowerConstantToTail_app_mono (p : ℕ) [NeZero p] (r k : ℕ) :
    Mono ((rootsUnityPrimePowerConstantToTail R p r).app k) := by
  let h := Nat.pow_dvd_pow p (Nat.le_add_right r k)
  haveI : IsClosedImmersion (rootsUnityInclusion R h) := rootsUnityInclusion_isClosedImmersion R h
  haveI : Mono (rootsUnityInclusionOver R h).left := by
    change Mono (rootsUnityInclusion R h)
    infer_instance
  haveI : Mono (rootsUnityInclusionOver R h) := Over.mono_of_mono_left _
  let F := (rootsUnityLeftExactSheafification R).1
  letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
  rw [rootsUnityPrimePowerConstantToTail_app]
  change Mono (F.map (rootsUnityInclusionOver R h))
  infer_instance

/-- Component monicity gives monicity of the actual natural transformation. -/
theorem rootsUnityPrimePowerConstantToTail_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerConstantToTail R p r) := by
  letI (k : ℕ) : Mono ((rootsUnityPrimePowerConstantToTail R p r).app k) :=
    rootsUnityPrimePowerConstantToTail_app_mono R p r k
  exact NatTrans.mono_of_mono_app _

/-- Derived left exactness of this sheaf-colimit functor preserves that monomorphism. -/
theorem rootsUnityPrimePowerConstantToTail_colim_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (colim.map (rootsUnityPrimePowerConstantToTail R p r)) := by
  letI : PreservesFiniteLimits
      (colim : (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⥤ _) :=
    (rootsUnityNatSheafColimitLeftExact R).2
  letI := rootsUnityPrimePowerConstantToTail_mono R p r
  infer_instance

/-- The constant-stage colimit inclusion has the canonical constant-cocone retraction. -/
theorem rootsUnityPrimePowerConstantStage_ι_retraction (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        colimit.desc ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X)
          (constCocone ℕ (rootsUnityCommGroupSheaf R (p ^ r)).X) = 𝟙 _ :=
  colimit.ι_desc (constCocone ℕ (rootsUnityCommGroupSheaf R (p ^ r)).X) k

/-- The original canonical inclusion into the actual sheaf colimit is mono. -/
theorem rootsUnityPrimePowerColimitι_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerColimitι R p r) := by
  haveI : Mono (colimit.ι ((Functor.const ℕ).obj
      (rootsUnityCommGroupSheaf R (p ^ r)).X) 0) :=
    mono_of_mono_fac (rootsUnityPrimePowerConstantStage_ι_retraction R p r 0)
  letI := rootsUnityPrimePowerConstantToTail_colim_mono R p r
  have h : Mono (colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) 0 ≫
      colim.map (rootsUnityPrimePowerConstantToTail R p r) ≫
      (rootsUnityPrimePowerTailColimitIso R p r).hom) := inferInstance
  simpa only [rootsUnityPrimePowerConstantToTail_colimit_stage] using! h

/-- The same canonical stage arrow is mono after bundling in internal commutative groups. -/
theorem rootsUnityPrimePowerColimitStage_mono (p : ℕ) [NeZero p] (r : ℕ) :
    Mono (rootsUnityPrimePowerColimitStage R p r) := by
  haveI : Mono ((CommGrp.forget _).map (rootsUnityPrimePowerColimitStage R p r)) :=
    rootsUnityPrimePowerColimitι_mono R p r
  exact (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).mono_of_mono_map
    inferInstance
end VasiuICM

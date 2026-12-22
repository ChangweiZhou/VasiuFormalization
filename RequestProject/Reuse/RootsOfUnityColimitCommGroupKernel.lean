import RequestProject.Reuse.RootsOfUnityColimitFiniteKernel
import RequestProject.Reuse.RootsOfUnityColimitStageMono
import RequestProject.Reuse.RootsOfUnityCommGroupKernel

/-! The original finite stage is the categorical kernel of native prime-power multiplication. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj VasiuICM.RootsUnityKernel
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Native p^r multiplication preserves the actual colimit group law. -/
theorem rootsUnityColimitPrimePower_isMonHom (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) := by
  let L := rootsUnityPrimePowerColimitCommGroup R p
  letI : IsCommMonObj L.toMon.X := L.comm
  let a : L.toMon ⟶ L.toMon := (𝟙 L.toMon) ^ (p ^ r)
  have ha : IsMonHom a.hom := a.isMonHom_hom
  simpa only [a, Mon.Hom.hom_pow, Mon.id_hom'] using! ha

/-- Bundle the literal native p^r endomorphism, with no new action. -/
def rootsUnityColimitPrimePower (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ rootsUnityPrimePowerColimitCommGroup R p := by
  let f := (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)
  letI : IsMonHom f := rootsUnityColimitPrimePower_isMonHom R p r
  exact InducedCategory.homMk (Grp.homMk f)

/-- The bundled arrow retains the exact native endomorphism. -/
theorem rootsUnityColimitPrimePower_underlying (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map (rootsUnityColimitPrimePower R p r) =
      (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r) := rfl

/-- The existing finite-stage inclusion is killed by the exact bundled native multiplication. -/
theorem rootsUnityColimitCommGroupKernel_comp_zero (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityPrimePowerColimitStage R p r ≫ rootsUnityColimitPrimePower R p r = 0 := by
  apply CommGrp.hom_ext
  change rootsUnityPrimePowerColimitι R p r ≫
    ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) = 1
  exact (rootsUnityColimitFiniteKernel_isPullback R p r).w

/-- Unique sheaf lifts through the original monic stage inclusion are automatically group maps. -/
theorem rootsUnityColimitCommGroupKernel_existsUnique_lift (p : ℕ) [NeZero p] (r : ℕ)
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (a : T ⟶ rootsUnityPrimePowerColimitCommGroup R p)
    (ha : a ≫ rootsUnityColimitPrimePower R p r = 0) :
    ∃! l : T ⟶ rootsUnityCommGroupSheaf R (p ^ r),
      l ≫ rootsUnityPrimePowerColimitStage R p r = a := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  let aa : T.X ⟶ (rootsUnityPrimePowerColimitCommGroup R p).X := U.map a
  haveI : IsMonHom aa := a.hom.hom.isMonHom_hom
  have hz : aa ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) = 1 := by
    have h := congrArg U.map ha
    rw [U.map_comp, rootsUnityColimitPrimePower_underlying, rootsUnityCommGroup_zero_underlying] at h
    exact h
  obtain ⟨l, hl, hu⟩ := rootsUnityColimitFiniteKernel_existsUnique_lift R p r T.X aa hz
  let j : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p r
  haveI : IsMonHom j := rootsUnityPrimePowerColimitι_isMonHom R p r
  haveI : Mono j := rootsUnityPrimePowerColimitι_mono R p r
  have hlj : l ≫ j = aa := hl
  letI : IsMonHom l := by
    apply isMonHom_of_pointwise
    · intro Y
      apply (cancel_mono j).1
      simp only [Category.assoc, hlj, MonObj.one_comp]
    · intro Y x y
      apply (cancel_mono j).1
      simp only [Category.assoc, hlj, MonObj.mul_comp]
  let ll : T ⟶ rootsUnityCommGroupSheaf R (p ^ r) := InducedCategory.homMk (Grp.homMk l)
  refine ⟨ll, ?_, ?_⟩
  · apply CommGrp.hom_ext
    exact hl
  · intro l' hl'
    apply CommGrp.hom_ext
    apply hu (U.map l')
    have h := congrArg U.map hl'
    rw [U.map_comp] at h
    exact h

/-- The kernel fork uses exactly the original canonical finite-stage inclusion. -/
def rootsUnityColimitCommGroupKernelFork (p : ℕ) [NeZero p] (r : ℕ) :
    KernelFork (rootsUnityColimitPrimePower R p r) :=
  KernelFork.ofι (rootsUnityPrimePowerColimitStage R p r)
    (rootsUnityColimitCommGroupKernel_comp_zero R p r)

/-- Its categorical kernel universal property is derived, not assumed. -/
def rootsUnityColimitCommGroupKernelIsLimit (p : ℕ) [NeZero p] (r : ℕ) :
    IsLimit (rootsUnityColimitCommGroupKernelFork R p r) := by
  letI := rootsUnityPrimePowerColimitStage_mono R p r
  apply KernelFork.IsLimit.ofι' (rootsUnityPrimePowerColimitStage R p r)
    (rootsUnityColimitCommGroupKernel_comp_zero R p r)
  intro T a ha
  have hex := rootsUnityColimitCommGroupKernel_existsUnique_lift R p r T a ha
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- The categorical kernel arrow has no change of finite-stage inclusion. -/
theorem rootsUnityColimitCommGroupKernelFork_ι (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityColimitCommGroupKernelFork R p r).ι = rootsUnityPrimePowerColimitStage R p r := rfl
end VasiuICM

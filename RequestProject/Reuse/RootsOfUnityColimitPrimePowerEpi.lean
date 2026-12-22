import RequestProject.Reuse.RootsOfUnityColimitCommGroupKernel
import RequestProject.Reuse.RootsOfUnityColimitPowerEpi

/-! Every native prime-power multiplication is epi on the original group colimit. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj VasiuICM.RootsUnityKernel
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The zeroth prime-power multiplication is the actual categorical identity. -/
theorem rootsUnityColimitPrimePower_zero (p : ℕ) [NeZero p] :
    rootsUnityColimitPrimePower R p 0 = 𝟙 (rootsUnityPrimePowerColimitCommGroup R p) := by
  apply CommGrp.hom_ext
  change (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ 0) = 𝟙 _
  simp only [pow_zero, pow_one]

/-- The native power action satisfies the literal successor composition law. -/
theorem rootsUnityColimitPrimePower_underlying_succ (p : ℕ) [NeZero p] (r : ℕ) :
    (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ (r + 1)) =
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) ≫
        ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) := by
  have h :
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) ≫
        ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) =
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) ^ p := by
    simpa only [Category.comp_id] using!
      (MonObj.comp_pow (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) p
        ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)))
  rw [pow_succ, pow_mul]
  exact h.symm

/-- Bundling retains the same successor composition, rather than introducing an iterated action. -/
theorem rootsUnityColimitPrimePower_succ (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityColimitPrimePower R p (r + 1) =
      rootsUnityColimitPrimePower R p r ≫ rootsUnityColimitPower R p := by
  apply CommGrp.hom_ext
  exact rootsUnityColimitPrimePower_underlying_succ R p r

/-- All native prime powers are epi on the exact underlying sheaf, including r = 0. -/
theorem rootsUnityColimitPrimePower_underlying_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) := by
  induction r with
  | zero =>
      simpa only [pow_zero, pow_one] using!
        (inferInstance : Epi (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X))
  | succ r ih =>
      haveI : Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) := ih
      haveI : Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) :=
        rootsUnityColimitPower_underlying_epi R p
      rw [rootsUnityColimitPrimePower_underlying_succ]
      infer_instance

/-- The existing prime-power arrow with its existing finite-stage kernel is epi internally. -/
theorem rootsUnityColimitPrimePower_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi (rootsUnityColimitPrimePower R p r) := by
  haveI : Epi ((CommGrp.forget _).map (rootsUnityColimitPrimePower R p r)) :=
    rootsUnityColimitPrimePower_underlying_epi R p r
  exact (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).epi_of_epi_map
    inferInstance
end VasiuICM

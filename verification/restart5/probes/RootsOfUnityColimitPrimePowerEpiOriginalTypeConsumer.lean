import RequestProject.Reuse.RootsOfUnityColimitPrimePowerEpi

noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj VasiuICM.RootsUnityKernel
namespace VasiuICMOriginalConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem consume_rootsUnityColimitPrimePower_zero (p : ℕ) [NeZero p] :
    rootsUnityColimitPrimePower R p 0 = 𝟙 (rootsUnityPrimePowerColimitCommGroup R p) := by
  exact VasiuICM.rootsUnityColimitPrimePower_zero R p

theorem consume_rootsUnityColimitPrimePower_underlying_succ (p : ℕ) [NeZero p] (r : ℕ) :
    (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ (r + 1)) =
      ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) ≫
        ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) := by
  exact VasiuICM.rootsUnityColimitPrimePower_underlying_succ R p r

theorem consume_rootsUnityColimitPrimePower_succ (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityColimitPrimePower R p (r + 1) =
      rootsUnityColimitPrimePower R p r ≫ rootsUnityColimitPower R p := by
  exact VasiuICM.rootsUnityColimitPrimePower_succ R p r

theorem consume_rootsUnityColimitPrimePower_underlying_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ (p ^ r)) := by
  exact VasiuICM.rootsUnityColimitPrimePower_underlying_epi R p r

theorem consume_rootsUnityColimitPrimePower_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi (rootsUnityColimitPrimePower R p r) := by
  exact VasiuICM.rootsUnityColimitPrimePower_epi R p r

end VasiuICMOriginalConsumer

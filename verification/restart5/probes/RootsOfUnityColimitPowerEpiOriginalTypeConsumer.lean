import RequestProject.Reuse.RootsOfUnityColimitPowerEpi
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityColimitPower_isMonHom (p : ℕ) [NeZero p] :
    IsMonHom ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) :=
  VasiuICM.rootsUnityColimitPower_isMonHom R p

def rootsUnityColimitPower (p : ℕ) [NeZero p] :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ rootsUnityPrimePowerColimitCommGroup R p :=
  VasiuICM.rootsUnityColimitPower R p

theorem rootsUnityColimitPower_underlying (p : ℕ) [NeZero p] :
    (CommGrp.forget _).map (rootsUnityColimitPower R p) =
      (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p :=
  VasiuICM.rootsUnityColimitPower_underlying R p

theorem rootsUnityColimitPower_stage_square (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) ≫
        rootsUnityPrimePowerColimitι R p r =
      rootsUnityPrimePowerColimitι R p (r + 1) ≫
        (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p :=
  VasiuICM.rootsUnityColimitPower_stage_square R p r

theorem rootsUnityColimitPower_underlying_epi (p : ℕ) [NeZero p] :
    Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) :=
  VasiuICM.rootsUnityColimitPower_underlying_epi R p

theorem rootsUnityColimitPower_epi (p : ℕ) [NeZero p] : Epi (rootsUnityColimitPower R p) :=
  VasiuICM.rootsUnityColimitPower_epi R p
end OriginalTypeConsumer

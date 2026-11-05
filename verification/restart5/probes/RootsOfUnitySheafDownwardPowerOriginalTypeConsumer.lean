import RequestProject.Reuse.RootsOfUnitySheafDownwardPower
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace OriginalTypeConsumer
open VasiuICM
variable (R : Type u) [CommRing R]

theorem rootsUnityPrimePowerSheafDown_underlying_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r)) :=
  VasiuICM.rootsUnityPrimePowerSheafDown_underlying_epi R p r

theorem rootsUnityPrimePowerSheafDown_epi (p : ℕ) [NeZero p] (r : ℕ) :
    Epi ((rootsUnityPrimePowerSheafDown R p).app r) :=
  VasiuICM.rootsUnityPrimePowerSheafDown_epi R p r

theorem rootsUnityPrimePowerSheafDown_comp_transition (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) ≫
        (CommGrp.forget _).map
          ((rootsUnityPrimePowerSheafDiagram R p).map (homOfLE r.le_succ)) =
      (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X) ^ p :=
  VasiuICM.rootsUnityPrimePowerSheafDown_comp_transition R p r
end OriginalTypeConsumer

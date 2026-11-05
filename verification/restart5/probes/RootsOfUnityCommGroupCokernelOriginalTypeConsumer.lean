import RequestProject.Reuse.RootsOfUnityCommGroupCokernel
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
open scoped CategoryTheory.MonObj VasiuICM.RootsUnityKernel
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example :
    let q := (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)
    Epi (q ⊗ₘ q) := by
  exact VasiuICM.rootsUnityPowerSheaf_tensor_epi R m n

example
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (d : (rootsUnityCommGroupSheaf R n).X ⟶ T.X)
    (hd : (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) ≫ d =
      (CommGrp.forget _).map e) : IsMonHom d := by
  exact VasiuICM.rootsUnitySheafQuotientDesc_isMonHom R m n T e d hd

example
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0) :
    ∃! d : rootsUnityCommGroupSheaf R n ⟶ T,
      rootsUnityCommGroupSheafPower R m n ≫ d = e := by
  exact VasiuICM.rootsUnityCommGroupQuotient_existsUnique_desc R m n T e he

example :
    CokernelCofork (rootsUnityCommGroupSheafKernelInclusion R m n) := by
  exact VasiuICM.rootsUnityCommGroupCokernelCofork R m n

example :
    IsColimit (rootsUnityCommGroupCokernelCofork R m n) := by
  exact VasiuICM.rootsUnityCommGroupCokernelIsColimit R m n

example :
    (rootsUnityCommGroupCokernelCofork R m n).π = rootsUnityCommGroupSheafPower R m n := by
  exact VasiuICM.rootsUnityCommGroupCokernelCofork_π R m n


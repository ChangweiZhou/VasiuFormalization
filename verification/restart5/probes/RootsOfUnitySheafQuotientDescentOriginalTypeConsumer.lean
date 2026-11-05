import RequestProject.Reuse.RootsOfUnitySheafQuotientDescent
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
open scoped CategoryTheory.MonObj VasiuICM.RootsUnityKernel
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example :
    EffectiveEpi ((CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)) := by
  exact VasiuICM.rootsUnityPowerSheaf_effectiveEpi R m n

example
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0)
    (Z : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))
    (x y : Z ⟶ (rootsUnityCommGroupSheaf R (m * n)).X)
    (hxy : x ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) =
      y ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)) :
    x ≫ (CommGrp.forget _).map e = y ≫ (CommGrp.forget _).map e := by
  exact VasiuICM.rootsUnitySheafQuotient_fibre_invariance R m n T e he Z x y hxy

example
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0) :
    ∃! d : (rootsUnityCommGroupSheaf R n).X ⟶ T.X,
      (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) ≫ d =
        (CommGrp.forget _).map e := by
  exact VasiuICM.rootsUnitySheafQuotient_existsUnique_desc R m n T e he


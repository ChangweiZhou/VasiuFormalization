import RequestProject.Reuse.RootsOfUnityCommGroupKernelLift
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example :
    Mono ((rootsUnityLeftExactSheafification R).1.map
      (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))) := by
  exact rootsUnitySheafKernelInclusion_mono R m n

example
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
    (a : T ⟶ rootsUnityCommGroupSheaf R (m * n))
    (l : T.X ⟶ (rootsUnityCommGroupSheaf R m).X)
    (hl : l ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafKernelInclusion R m n) =
      (CommGrp.forget _).map a) : IsMonHom l := by
  exact rootsUnitySheafKernelLift_isMonHom R m n T a l hl

example :
    let F := (rootsUnityLeftExactSheafification R).1
    ∀ (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1))))
      (a : T ⟶ rootsUnityCommGroupSheaf R (m * n))
      (b : T.X ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))
      (_ : (CommGrp.forget _).map a ≫ F.map (rootsUnityPowerMapOver R m n) =
        b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))),
      ∃! l : T ⟶ rootsUnityCommGroupSheaf R m,
        l ≫ rootsUnityCommGroupSheafKernelInclusion R m n = a := by
  exact rootsUnityCommGroupKernel_existsUnique_lift R m n

example :
    Mono (rootsUnityCommGroupSheafKernelInclusion R m n) ∧
      Epi (rootsUnityCommGroupSheafPower R m n) := by
  exact rootsUnityCommGroupKernel_mono_epi R m n


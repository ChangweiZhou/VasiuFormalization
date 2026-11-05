import RequestProject.Reuse.RootsOfUnityCommGroupKernel
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
open scoped CategoryTheory.MonObj VasiuICM.RootsUnityKernel
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example
    (A B : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))) : A ⟶ B := by
  exact rootsUnityCommGroupZero R A B

example
    (A B : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))) :
    (CommGrp.forget _).map (0 : A ⟶ B) = (1 : A.X ⟶ B.X) := rfl

/-- The mapped identity section agrees with the canonical unit of the same transported group. -/
theorem rootsUnitySheafKernel_unit_alignment (n : ℕ) [NeZero n]
    (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer + 1)))
    (b : T ⟶ (rootsUnityLeftExactSheafification R).1.obj
      (𝟙_ (Over (Spec (CommRingCat.of R))))) :
    b ≫ (rootsUnityLeftExactSheafification R).1.map
      (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) =
      (1 : T ⟶ (rootsUnityCommGroupSheaf R n).X) := by
  exact VasiuICM.rootsUnitySheafKernel_unit_alignment R n T b

example :
    rootsUnityCommGroupSheafKernelInclusion R m n ≫ rootsUnityCommGroupSheafPower R m n = 0 := by
  exact rootsUnityCommGroupKernel_comp_zero R m n

example : KernelFork (rootsUnityCommGroupSheafPower R m n) := by
  exact rootsUnityCommGroupKernelFork R m n

example : IsLimit (rootsUnityCommGroupKernelFork R m n) := by
  exact rootsUnityCommGroupKernelIsLimit R m n

example :
    (rootsUnityCommGroupKernelFork R m n).ι = rootsUnityCommGroupSheafKernelInclusion R m n := rfl

/-- The same categorical kernel retains the established epimorphic power map. -/
theorem rootsUnityCommGroupKernel_epi : Epi (rootsUnityCommGroupSheafPower R m n) := by
  exact VasiuICM.rootsUnityCommGroupKernel_epi R m n


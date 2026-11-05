import RequestProject.Reuse.RootsOfUnitySheafKernelDiagram
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
example : IsPullback (rootsUnityInclusionOver R (Nat.dvd_mul_right m n))
    (toUnit (rootsUnityCommGroupScheme R m).overObj) (rootsUnityPowerMapOver R m n)
    (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) := rootsUnityPowerKernel_isPullback R m n
example : rootsUnityOriginalCommGrp R m ⟶ rootsUnityOriginalCommGrp R (m*n) := rootsUnityOriginalCommGrpKernelInclusion R m n
example : rootsUnityCommGroupSheaf R m ⟶ rootsUnityCommGroupSheaf R (m*n) := rootsUnityCommGroupSheafKernelInclusion R m n
example : (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1)))).map
    (rootsUnityCommGroupSheafKernelInclusion R m n) =
    (rootsUnityLeftExactSheafification R).1.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)) :=
  rootsUnityCommGroupSheafKernelInclusion_underlying R m n
example : let F := (rootsUnityLeftExactSheafification R).1
    Nonempty (IsTerminal (F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))) ∧
    IsPullback (F.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)))
      (F.map (toUnit (rootsUnityCommGroupScheme R m).overObj))
      (F.map (rootsUnityPowerMapOver R m n))
      (F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))) ∧
    Epi (F.map (rootsUnityPowerMapOver R m n)) := rootsUnitySheafKernel_diagram R m n
example : let F := (rootsUnityLeftExactSheafification R).1
    ∀ (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (uConsumer+1)))
      (a : T ⟶ F.obj (rootsUnityCommGroupScheme R (m*n)).overObj)
      (b : T ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))))
      (_ : a ≫ F.map (rootsUnityPowerMapOver R m n) =
        b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj))),
      ∃! l : T ⟶ F.obj (rootsUnityCommGroupScheme R m).overObj,
        l ≫ F.map (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)) = a ∧
        l ≫ F.map (toUnit (rootsUnityCommGroupScheme R m).overObj) = b :=
  rootsUnitySheafKernel_existsUnique_lift R m n

import RequestProject.Reuse.RootsOfUnityIntrinsicTorsionIso
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n)
example (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj)
    (ha : a ≫ (rootsUnityCommGroupScheme R n).mulByNOver m = 1) :
    ∃! b : Y ⟶ (rootsUnityCommGroupScheme R m).overObj,
      b ≫ rootsUnityInclusionOver R hmn = a :=
  rootsUnityInclusion_existsUnique_lift R hmn Y a ha
example : rootsUnityInclusionOver R hmn ≫ (rootsUnityCommGroupScheme R n).mulByNOver m = 1 :=
  rootsUnityInclusion_comp_mulByN R hmn
example :
    ∃ e : (rootsUnityCommGroupScheme R m).overObj ≅
        ((rootsUnityCommGroupScheme R n).torsion m).overObj,
      e.hom ≫ (rootsUnityCommGroupScheme R n).torsionInclOver m =
        rootsUnityInclusionOver R hmn ∧
      e.inv ≫ rootsUnityInclusionOver R hmn =
        (rootsUnityCommGroupScheme R n).torsionInclOver m ∧
      IsMonHom e.hom ∧ IsMonHom e.inv :=
  rootsUnity_exists_intrinsicTorsionIso R hmn
example :
    ∃ e : (rootsUnityCommGroupScheme R m).overObj ≅
        ((rootsUnityCommGroupScheme R n).torsion m).overObj,
      e.hom.left ≫ (rootsUnityCommGroupScheme R n).torsionIncl m =
        rootsUnityInclusion R hmn ∧
      e.inv.left ≫ rootsUnityInclusion R hmn =
        (rootsUnityCommGroupScheme R n).torsionIncl m := by
  obtain ⟨e, he, hi, _, _⟩ := rootsUnity_exists_intrinsicTorsionIso R hmn
  exact ⟨e, congrArg (fun q => q.left) he, congrArg (fun q => q.left) hi⟩

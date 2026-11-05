import RequestProject.Reuse.RootsOfUnityIntrinsicMultiplication
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
open scoped CategoryTheory.MonObj
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n]
    (m : ℕ) (Y : Over (Spec (CommRingCat.of R)))
    (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj) :
    rootsUnitySchemePointEquiv R n Y (a ≫ (rootsUnityCommGroupScheme R n).mulByNOver m) =
      (rootsUnitySchemePointEquiv R n Y a) ^ m := rootsUnity_mulByN_point R n m Y a
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).mulByNOver n =
      (1 : (rootsUnityCommGroupScheme R n).overObj ⟶ (rootsUnityCommGroupScheme R n).overObj) :=
  rootsUnity_mulByNOver_self R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).mulByN n =
      (rootsUnityCommGroupScheme R n).hom ≫ (rootsUnityCommGroupScheme R n).one :=
  rootsUnity_mulByN_self R n
example (R : Type uConsumer) [CommRing R] (p r : ℕ) [NeZero (p ^ r)] :
    IsFinite (rootsUnityCommGroupScheme R (p ^ r)).hom ∧
      Flat (rootsUnityCommGroupScheme R (p ^ r)).hom ∧
      LocallyOfFinitePresentation (rootsUnityCommGroupScheme R (p ^ r)).hom ∧
      (rootsUnityCommGroupScheme R (p ^ r)).mulByN (p ^ r) =
        (rootsUnityCommGroupScheme R (p ^ r)).hom ≫ (rootsUnityCommGroupScheme R (p ^ r)).one := by
  obtain ⟨hF, hfl, hP⟩ := rootsUnityCommGroupScheme_finite_flat_lfp R (p ^ r)
  exact ⟨hF, hfl, hP, rootsUnity_mulByN_self R (p ^ r)⟩

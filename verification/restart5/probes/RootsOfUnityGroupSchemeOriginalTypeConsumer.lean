import RequestProject.Reuse.RootsOfUnityGroupScheme
noncomputable section
universe uConsumer
open CategoryTheory Opposite AlgebraicGeometry VasiuICM
open scoped CategoryTheory.MonObj
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n]
    (Y : Over (Spec (CommRingCat.of R))) :
    (Y ⟶ Over.mk (rootsUnityStructure R n)) ≃ rootsOfUnity n Γ(Y.left, ⊤) :=
  rootsUnitySchemePointEquiv R n Y
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityOverFunctor R n ⋙ forget _).RepresentableBy (Over.mk (rootsUnityStructure R n)) :=
  rootsUnityRepresentableBy R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n]
    {Y Z : Over (Spec (CommRingCat.of R))} (v : Z ⟶ Y)
    (g : Y ⟶ Over.mk (rootsUnityStructure R n)) :
    rootsUnitySchemePointEquiv R n Z (v ≫ g) =
      restrictRootsOfUnity v.left.appTop.hom n (rootsUnitySchemePointEquiv R n Y g) :=
  rootsUnitySchemePointEquiv_naturality R n v g
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    CommGroupSchemeOver (Spec (CommRingCat.of R)) := rootsUnityCommGroupScheme R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).carrier = Spec (CommRingCat.of (rootsUnityAlgebra R n)) := rfl
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupScheme R n).hom = rootsUnityStructure R n := rfl
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    IsFinite (rootsUnityCommGroupScheme R n).hom ∧ Flat (rootsUnityCommGroupScheme R n).hom ∧
      LocallyOfFinitePresentation (rootsUnityCommGroupScheme R n).hom :=
  rootsUnityCommGroupScheme_finite_flat_lfp R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))) (a b : Y ⟶ Over.mk (rootsUnityStructure R n)),
      rootsUnitySchemePointEquiv R n Y (a * b) =
        rootsUnitySchemePointEquiv R n Y a * rootsUnitySchemePointEquiv R n Y b := rootsUnitySchemePointEquiv_mul R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))),
      rootsUnitySchemePointEquiv R n Y (1 : Y ⟶ Over.mk (rootsUnityStructure R n)) = 1 := rootsUnitySchemePointEquiv_one R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    ∀ (Y : Over (Spec (CommRingCat.of R))) (a : Y ⟶ Over.mk (rootsUnityStructure R n)),
      rootsUnitySchemePointEquiv R n Y a⁻¹ = (rootsUnitySchemePointEquiv R n Y a)⁻¹ := rootsUnitySchemePointEquiv_inv R n
example (R : Type uConsumer) [CommRing R] (n : ℕ) [NeZero n] :
    letI := rootsUnityGrpObj R n
    IsCommMonObj (Over.mk (rootsUnityStructure R n)) := rootsUnityIsCommMonObj R n

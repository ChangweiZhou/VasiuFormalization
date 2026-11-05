import RequestProject.Reuse.RootsOfUnityPowerLocalLift
noncomputable section
universe uConsumer
open CategoryTheory Limits AlgebraicGeometry VasiuICM
variable (R : Type uConsumer) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]
variable (Y : Over (Spec (CommRingCat.of R)))
variable (a : Y ⟶ (rootsUnityCommGroupScheme R n).overObj)
example : Scheme.{uConsumer} := rootsUnityPowerLiftCarrier R m n Y a
example : rootsUnityPowerLiftCarrier R m n Y a ⟶ Y.left := rootsUnityPowerLiftCover R m n Y a
example : Over (Spec (CommRingCat.of R)) := rootsUnityPowerLiftOver R m n Y a
example : rootsUnityPowerLiftOver R m n Y a ⟶ Y := rootsUnityPowerLiftProjection R m n Y a
example : rootsUnityPowerLiftOver R m n Y a ⟶ (rootsUnityCommGroupScheme R (m*n)).overObj :=
  rootsUnityPowerLiftPoint R m n Y a
example : rootsUnityPowerLiftPoint R m n Y a ≫ rootsUnityPowerMapOver R m n =
    rootsUnityPowerLiftProjection R m n Y a ≫ a := rootsUnityPowerLiftPoint_square R m n Y a
example : IsFinite (rootsUnityPowerLiftCover R m n Y a) ∧
    Flat (rootsUnityPowerLiftCover R m n Y a) ∧
    Surjective (rootsUnityPowerLiftCover R m n Y a) ∧
    LocallyOfFinitePresentation (rootsUnityPowerLiftCover R m n Y a) :=
  rootsUnityPowerLiftCover_geometry R m n Y a
example : Presieve.singleton (rootsUnityPowerLiftCover R m n Y a) ∈
    Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) Y.left :=
  rootsUnityPowerLiftCover_mem_precoverage R m n Y a
example : rootsUnityPowerLiftCarrier R m n Y a = pullback (rootsUnityPowerMap R m n) a.left := rfl
example : (rootsUnityPowerLiftPoint R m n Y a).left =
    pullback.fst (rootsUnityPowerMap R m n) a.left := rfl
example : (rootsUnityPowerLiftProjection R m n Y a).left =
    pullback.snd (rootsUnityPowerMap R m n) a.left := rfl

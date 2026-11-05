import RequestProject.Reuse.RootsOfUnityPrimePowerTower
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry Polynomial VasiuICM
open scoped CategoryTheory.MonObj
variable (R : Type uConsumer) [CommRing R] (p : ℕ) [NeZero p]
example (n : ℕ) : (rootsUnityCommGroupScheme R (p ^ n)).overObj ≅
    ((rootsUnityCommGroupScheme R (p ^ (n + 1))).torsion (p ^ n)).overObj :=
  rootsUnityPrimePowerComparison R p n
example (n : ℕ) :
    (rootsUnityPrimePowerComparison R p n).hom ≫
        (rootsUnityCommGroupScheme R (p ^ (n + 1))).torsionInclOver (p ^ n) =
      rootsUnityInclusionOver R (Nat.pow_dvd_pow p n.le_succ) ∧
    (rootsUnityPrimePowerComparison R p n).inv ≫
        rootsUnityInclusionOver R (Nat.pow_dvd_pow p n.le_succ) =
      (rootsUnityCommGroupScheme R (p ^ (n + 1))).torsionInclOver (p ^ n) ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).hom ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).inv :=
  rootsUnityPrimePowerComparison_spec R p n
example : PDivisibleGroup (Spec (CommRingCat.of R)) p := rootsUnityPrimePowerTower R p
example (n : ℕ) : (rootsUnityPrimePowerTower R p).stage n = rootsUnityCommGroupScheme R (p ^ n) :=
  rootsUnityPrimePowerTower_stage R p n
example (n : ℕ) : (rootsUnityPrimePowerTower R p).transition n =
    Spec.map (CommRingCat.ofHom (rootsUnityInclusionAlgHom R (Nat.pow_dvd_pow p n.le_succ)).toRingHom) :=
  rootsUnityPrimePowerTower_transition R p n
example (n : ℕ) : rootsUnityInclusionAlgHom R (Nat.pow_dvd_pow p n.le_succ)
    (AdjoinRoot.root ((X : R[X]) ^ (p ^ (n + 1)) - 1)) =
    AdjoinRoot.root ((X : R[X]) ^ (p ^ n) - 1) := rootsUnityPrimePowerTower_coordinate R p n
example (n : ℕ) : ((rootsUnityPrimePowerTower R p).stage n).overObj ⟶
    ((rootsUnityPrimePowerTower R p).stage (n + 1)).overObj := rootsUnityPrimePowerTower_transitionOver R p n
example (n : ℕ) : IsMonHom (rootsUnityPrimePowerTower_transitionOver R p n) :=
  rootsUnityPrimePowerTower_transition_isMonHom R p n
example (n : ℕ) : (rootsUnityPrimePowerTower R p).torsionIso n =
    (Over.forget (Spec (CommRingCat.of R))).mapIso (rootsUnityPrimePowerComparison R p n) :=
  rootsUnityPrimePowerTower_torsionIso R p n
example (n : ℕ) :
    (rootsUnityPrimePowerComparison R p n).hom ≫
        ((rootsUnityPrimePowerTower R p).stage (n + 1)).torsionInclOver (p ^ n) =
      rootsUnityPrimePowerTower_transitionOver R p n ∧
    (rootsUnityPrimePowerComparison R p n).inv ≫
        rootsUnityPrimePowerTower_transitionOver R p n =
      ((rootsUnityPrimePowerTower R p).stage (n + 1)).torsionInclOver (p ^ n) ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).hom ∧
    IsMonHom (rootsUnityPrimePowerComparison R p n).inv := rootsUnityPrimePowerTower_comparison R p n
example (n : ℕ) : IsFinite ((rootsUnityPrimePowerTower R p).stage n).hom ∧
    Flat ((rootsUnityPrimePowerTower R p).stage n).hom ∧
    LocallyOfFinitePresentation ((rootsUnityPrimePowerTower R p).stage n).hom :=
  (rootsUnityPrimePowerTower R p).finiteLocallyFree n
example (n : ℕ) : IsClosedImmersion ((rootsUnityPrimePowerTower R p).transition n) :=
  (rootsUnityPrimePowerTower R p).transition_isClosedImmersion n
example (n : ℕ) : ((rootsUnityPrimePowerTower R p).stage n).mulByN (p ^ n) =
    ((rootsUnityPrimePowerTower R p).stage n).hom ≫ ((rootsUnityPrimePowerTower R p).stage n).one :=
  (rootsUnityPrimePowerTower R p).killed_by n
example (n : ℕ) : ((rootsUnityPrimePowerTower R p).torsionIso n).hom ≫
    ((rootsUnityPrimePowerTower R p).stage (n+1)).torsionIncl (p^n) =
      (rootsUnityPrimePowerTower R p).transition n :=
  (rootsUnityPrimePowerTower R p).torsionIso_comp_incl n

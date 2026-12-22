import RequestProject.Concrete.ReductiveGroupSchemeSGA3
import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Vasiu.StandardModularClosureGeometricReductivity

/-!
# `GL₂` is split reductive in the strong (SGA 3-oriented) sense

For every integral domain `R : Type`, the represented
`GL₂ = GeneralLinearCoordinate.affineGroup (Fin 2) R` satisfies
`AffineGroupHopf.IsSplitReductiveSGA3`:

* the weighted root-generation datum is `GL2SplitReductive.splitReductiveDatum`
  (diagonal rank-two torus, roots `±(1, -1)`);
* smoothness: `R[GL₂]` is the localization of `R[x₁₁, x₁₂, x₂₁, x₂₂]` at the
  determinant (`gl2_isSmooth`, valid over any commutative ring);
* reductive geometric fibres (`gl2_hasReductiveGeometricFibres`, valid over any
  commutative ring): every geometric fibre is identified, as a Hopf algebra,
  with `K[GL₂]` (`coordinateBaseChangeBialgEquiv`), which is a domain, hence
  connected; intrinsic linear unipotence, applied to this identification as a
  two-dimensional representation, is the matrix unipotence used by the
  characteristic-free `GL₂` commutator argument
  `StandardModularClosureGeometricReductivity.smooth_normal_unipotent_closedSubgroup_eq_trivial_via`;
* the root datum is the `A₁` datum on `{α, -α}` with `α = (1, -1)` and coroot
  `α^∨ = e₁^* - e₂^*`, so `⟨α, α^∨⟩ = 2`.

As in `RequestProject/Concrete/ReductiveGroupSchemeSGA3.lean`, the coroot is
only an abstract cocharacter.
-/

namespace VasiuICM

namespace GL2SGA3

open AffineGroupHopf
open StandardModularGL2GeometricReductivity
open StandardModularClosureGeometricReductivity

section AnyRing

variable (R : Type) [CommRing R]

noncomputable local instance : HopfAlgebra R
    (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

/-- Represented `GL₂` is smooth over every commutative ring. -/
theorem gl2_isSmooth :
    (GeneralLinearCoordinate.affineGroup (Fin 2) R).IsSmooth := by
  letI : Algebra.Smooth R (MvPolynomial (Fin 2 × Fin 2) R) :=
    ⟨inferInstance, inferInstance⟩
  letI : Algebra.Smooth (MvPolynomial (Fin 2 × Fin 2) R)
      (GeneralLinearCoordinate.Coordinate (Fin 2) R) :=
    Algebra.Smooth.of_isLocalization_Away
      (GeneralLinearCoordinate.universalDeterminant (Fin 2) R)
  exact Algebra.Smooth.comp R (MvPolynomial (Fin 2 × Fin 2) R)
    (GeneralLinearCoordinate.Coordinate (Fin 2) R)

/-- **Represented `GL₂` over any commutative ring has reductive geometric
fibres** in the intrinsic sense of `HasReductiveGeometricFibres`. -/
theorem gl2_hasReductiveGeometricFibres :
    HasReductiveGeometricFibres.{0, 0}
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) := by
  intro K _ _ _
  let G := (GeneralLinearCoordinate.affineGroup (Fin 2) R).baseChange K
  let e : G.Coord ≃ₐc[K] (StandardGL2 K).Coord :=
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) R K
  refine ⟨(gl2_isSmooth R).baseChange K, ?_, ?_⟩
  · letI : IsDomain (StandardGL2 K).Coord := by
      change IsDomain (Localization.Away
        (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
      exact IsLocalization.isDomain_of_le_nonZeroDivisors
        (M := Submonoid.powers
          (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
        (S := Localization.Away
          (GeneralLinearCoordinate.universalDeterminant (Fin 2) K))
        (powers_le_nonZeroDivisors_of_noZeroDivisors
          GL2SplitReductive.universalDeterminant_ne_zero)
    letI : IsDomain G.Coord :=
      e.toAlgEquiv.toRingEquiv.isDomain_iff.mpr inferInstance
    letI : IrreducibleSpace (PrimeSpectrum G.Coord) :=
      PrimeSpectrum.irreducibleSpace
    exact IrreducibleSpace.connectedSpace _
  · intro H hsmooth _ hnormal hunipotent
    apply smooth_normal_unipotent_closedSubgroup_eq_trivial_via e H hsmooth hnormal
    intro A _ _ g hg
    let rho : AffineGroupHopf.Hom G (StandardGL2 K) := e.symm.toBialgHom
    have h := hunipotent.2 (Fin 2) A g hg rho
    simpa [rho, MatrixIsUnipotent, pointsMulEquivOfCoordEquiv] using! h

end AnyRing

/-- The coroot `e₁^* - e₂^*` of the root `α = (1, -1)`. -/
noncomputable def upperCoroot : Module.Dual ℤ (Fin 2 → ℤ) :=
  LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 0 -
    LinearMap.proj (R := ℤ) (φ := fun _ : Fin 2 => ℤ) 1

theorem upperCoroot_upperWeight :
    upperCoroot GL2SplitReductive.upperWeight = 2 := by
  show GL2SplitReductive.upperWeight 0 - GL2SplitReductive.upperWeight 1 = 2
  rfl

theorem mem_roots_iff (x : Fin 2 → ℤ) :
    x ∈ GL2SplitReductive.roots ↔
      x = GL2SplitReductive.upperWeight ∨ x = -GL2SplitReductive.upperWeight :=
  GL2SplitReductive.mem_roots_iff x

variable (R : Type) [CommRing R] [IsDomain R]

/-- **The strong split reductive datum of `GL₂` over an integral domain.** -/
noncomputable def sga3Datum :
    SplitReductiveSGA3Datum.{0, 0}
      (GeneralLinearCoordinate.affineGroup (Fin 2) R) where
  toSplitReductiveDatum := GL2SplitReductive.splitReductiveDatum (R := R)
  smooth := gl2_isSmooth R
  reductiveGeometricFibres := gl2_hasReductiveGeometricFibres R
  rootDatum := rankOneRootDatum (S := GL2SplitReductive.roots)
    mem_roots_iff upperCoroot_upperWeight
  rootDatum_pairing := rfl
  rootDatum_root := fun _ => rfl
  rootDatum_reduced := rankOneRootDatum_isReduced mem_roots_iff upperCoroot_upperWeight

/-- **`GL₂` over an integral domain is split reductive in the strong
(SGA 3-oriented) sense.** -/
theorem isSplitReductiveSGA3 :
    IsSplitReductiveSGA3.{0, 0} (GeneralLinearCoordinate.affineGroup (Fin 2) R) :=
  ⟨sga3Datum R⟩

/-- The case of the integral base `ℤ_(p)`. -/
theorem isSplitReductiveSGA3_intLocalizedAt (p : ℕ) (hp : p.Prime) :
    IsSplitReductiveSGA3.{0, 0}
      (GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)) :=
  isSplitReductiveSGA3 (IntLocalizedAt p hp)

end GL2SGA3

end VasiuICM

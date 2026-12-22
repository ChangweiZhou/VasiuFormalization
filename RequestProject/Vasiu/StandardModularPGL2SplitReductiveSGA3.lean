import RequestProject.Concrete.ReductiveGroupSchemeSGA3
import RequestProject.Vasiu.StandardModularPGL2SplitReductive
import RequestProject.Vasiu.StandardModularPGL2GeometricReductivity

/-!
# The integral `PGL₂` over `ℤ_(p)`, `p ≥ 5`, is split reductive in the strong sense

The exact integral adjoint model
`GL2AdjointIntegralModel.integralPGL2 p hp` (the scheme-theoretic image of the
adjoint representation `GL₂ → GL₃` over `ℤ_(p)`) satisfies
`AffineGroupHopf.IsSplitReductiveSGA3` when `5 ≤ p`:

* the weighted root-generation datum is
  `StandardModularPGL2SplitReductive.splitReductiveDatum` (rank-one torus
  through the ratio character, roots `±1 ∈ ℤ¹`);
* smoothness is `GL2AdjointIntegralModel.integralPGL2_isSmooth` (needs `5 ≤ p`);
* reductive geometric fibres
  (`integralPGL2_hasIntrinsicReductiveGeometricFibres`): the existing
  `StandardModularPGL2GeometricReductivity.integralPGL2_hasReductiveGeometricFibres`
  tests unipotence in the faithful adjoint embedding into `GL₃`; intrinsic
  linear unipotence applied to that embedding (composed with the comparison
  `(GL₃/ℤ_(p))_K ≅ GL₃/K`, see `gl3Fibre_matrix`) gives exactly that
  condition;
* the root datum is the `A₁` datum on `{α, -α}` with `α = 1` (the ratio
  character `diag(a, b) ↦ a/b` generates `X*(T)`) and coroot `α^∨ = 2 · e₁^*`
  (the cocharacter `t ↦ diag(t, t⁻¹) = diag(t², 1)` modulo the centre), so
  `⟨α, α^∨⟩ = 2`.

The hypothesis `5 ≤ p` is inherited from the existing smoothness and
geometric-fibre theorems for this model.
-/

namespace VasiuICM
namespace PGL2SGA3

open AffineGroupHopf
open GL2AdjointBase
open StandardModularPGL2GeometricReductivity

variable (p : ℕ) (hp : p.Prime)

noncomputable local instance : HopfAlgebra (IntLocalizedAt p hp)
    (GeneralLinearCoordinate.Coordinate (Fin 3) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) (IntLocalizedAt p hp)

noncomputable local instance (K : Type) [CommRing K] : HopfAlgebra K
    (GeneralLinearCoordinate.Coordinate (Fin 3) K) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) K

/-- The base-changed `GL₃` fibre, viewed as a representation into `GL₃/K`,
gives on `K`-points the matrix of `integralGL3FibrePointsEquiv`. -/
theorem gl3Fibre_matrix
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K]
    (y : ((gl3 (IntLocalizedAt p hp)).baseChange K).Points K) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) K
        (AffineGroupHopf.Hom.pointsMap (A := K)
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 3)
            (IntLocalizedAt p hp) K).symm.toBialgHom :
            AffineGroupHopf.Hom ((gl3 (IntLocalizedAt p hp)).baseChange K)
              (GeneralLinearCoordinate.affineGroup (Fin 3) K)) y) =
      integralGL3FibrePointsEquiv p hp K y := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change y ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 3)
            (IntLocalizedAt p hp) K).symm
          (GeneralLinearCoordinate.entry (Fin 3) K i j)) =
    y ((1 : K) ⊗ₜ[IntLocalizedAt p hp]
      GeneralLinearCoordinate.entry (Fin 3) (IntLocalizedAt p hp) i j)
  congr 1
  exact GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry (Fin 3)
    (IntLocalizedAt p hp) K i j

/-- **The exact integral `PGL₂` has reductive geometric fibres** in the
intrinsic sense of `HasReductiveGeometricFibres` (for `p ≥ 5`). -/
theorem integralPGL2_hasIntrinsicReductiveGeometricFibres (five_le_p : 5 ≤ p) :
    HasReductiveGeometricFibres.{0, 0}
      (GL2AdjointIntegralModel.integralPGL2 p hp) := by
  intro K _ _ _
  have hExact := integralPGL2_hasReductiveGeometricFibres p hp five_le_p K
  refine ⟨hExact.1, hExact.2.1, ?_⟩
  intro H hsmooth hconnected hnormal hunipotent
  apply hExact.2.2 H hsmooth hconnected hnormal
  intro h hh
  let G := (GL2AdjointIntegralModel.integralPGL2 p hp).baseChange K
  let psi : AffineGroupHopf.Hom ((gl3 (IntLocalizedAt p hp)).baseChange K)
      (GeneralLinearCoordinate.affineGroup (Fin 3) K) :=
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 3)
      (IntLocalizedAt p hp) K).symm.toBialgHom
  let rho : AffineGroupHopf.Hom G (GeneralLinearCoordinate.affineGroup (Fin 3) K) :=
    AffineGroupHopf.Hom.comp psi
      ((GL2AdjointIntegralModel.integralAdjointClosedSubgroup p hp).inclusion.baseChange K)
  have hu := hunipotent.2 (Fin 3) K h hh rho
  unfold AdjointMatrixIsUnipotent
  rw [← gl3Fibre_matrix p hp K]
  simpa [rho, psi, AffineGroupHopf.Hom.pointsMap_comp] using! hu

/-- The coroot `2 · e₁^*` of the root `α = 1 ∈ ℤ¹`. -/
noncomputable def upperCoroot : Module.Dual ℤ (Fin 1 → ℤ) :=
  2 • LinearMap.proj (R := ℤ) (φ := fun _ : Fin 1 => ℤ) 0

theorem upperCoroot_upperWeight :
    upperCoroot StandardModularPGL2SplitReductive.upperWeightOne = 2 := by
  show 2 * StandardModularPGL2SplitReductive.upperWeightOne 0 = 2
  rfl

theorem mem_roots_iff (x : Fin 1 → ℤ) :
    x ∈ StandardModularPGL2SplitReductive.roots ↔
      x = StandardModularPGL2SplitReductive.upperWeightOne ∨
        x = -StandardModularPGL2SplitReductive.upperWeightOne :=
  StandardModularPGL2SplitReductive.mem_roots_iff x

/-- **The strong split reductive datum of the exact integral `PGL₂`**
(`p ≥ 5`). -/
noncomputable def sga3Datum (five_le_p : 5 ≤ p) :
    SplitReductiveSGA3Datum.{0, 0} (GL2AdjointIntegralModel.integralPGL2 p hp) where
  toSplitReductiveDatum := StandardModularPGL2SplitReductive.splitReductiveDatum p hp
  smooth := GL2AdjointIntegralModel.integralPGL2_isSmooth p hp five_le_p
  reductiveGeometricFibres :=
    integralPGL2_hasIntrinsicReductiveGeometricFibres p hp five_le_p
  rootDatum := rankOneRootDatum (S := StandardModularPGL2SplitReductive.roots)
    mem_roots_iff upperCoroot_upperWeight
  rootDatum_pairing := rfl
  rootDatum_root := fun _ => rfl
  rootDatum_reduced := rankOneRootDatum_isReduced mem_roots_iff upperCoroot_upperWeight

/-- **The exact integral `PGL₂` over `ℤ_(p)`, `p ≥ 5`, is split reductive in
the strong (SGA 3-oriented) sense.** -/
theorem isSplitReductiveSGA3 (five_le_p : 5 ≤ p) :
    IsSplitReductiveSGA3.{0, 0} (GL2AdjointIntegralModel.integralPGL2 p hp) :=
  ⟨sga3Datum p hp five_le_p⟩

end PGL2SGA3
end VasiuICM

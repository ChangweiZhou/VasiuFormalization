import RequestProject.Concrete.GoodLattice
import RequestProject.Vasiu.ModularCurveShimuraDatum

/-!
# The standard good-lattice context for the modular curve

This module constructs the actual rank-two symplectic representation and
`Z_(p)`-lattice used by the modular `GL₂` Hodge cover.  The representation is
the canonical identification `GL₂ = GSp₂`: every invertible two-by-two matrix
rescales the standard alternating form by its determinant.
-/

namespace VasiuICM
namespace ModularCurveGoodLattice

open scoped Matrix
open ModularCurveShimura

/-- Rational points of the represented modular `GL₂`, identified with linear
automorphisms of the standard rational plane. -/
noncomputable def pointsLinearEquiv :
    rationalGroup.Points ℚ ≃* ((Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).trans
    (Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ (Fin 2 → ℚ)))

/-- The rank-two determinant identity: an invertible matrix scales the
standard alternating form by its determinant. -/
theorem matrix_isSimilitudeWithFactor (g : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
    IsSimilitudeWithFactor (standardSymplecticOn ℚ)
      ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv)
      (Matrix.GeneralLinearGroup.det g) := by
  intro x y
  simp only [standardSymplecticOn_apply]
  change
    ((g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ x) 0 *
          ((g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ y) 1 -
        ((g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ x) 1 *
          ((g : Matrix (Fin 2) (Fin 2) ℚ) *ᵥ y) 0 =
      (((Matrix.GeneralLinearGroup.det g : ℚˣ) : ℚ) *
        (x 0 * y 1 - x 1 * y 0))
  rw [show ((Matrix.GeneralLinearGroup.det g : ℚˣ) : ℚ) =
      (g : Matrix (Fin 2) (Fin 2) ℚ).det by rfl,
    Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The actual faithful symplectic-similitude representation of the modular
cover on its standard rational plane. -/
noncomputable def symplecticEmbedding :
    rationalGroup.Points ℚ →* similitudeGroup (standardSymplecticOn ℚ) where
  toFun g := ⟨pointsLinearEquiv g, by
    let m := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g
    refine ⟨Matrix.GeneralLinearGroup.det m, ?_⟩
    simpa [pointsLinearEquiv, m] using! matrix_isSimilitudeWithFactor m⟩
  map_one' := by
    apply Subtype.ext
    exact map_one pointsLinearEquiv
  map_mul' g h := by
    apply Subtype.ext
    exact map_mul pointsLinearEquiv g h

theorem symplecticEmbedding_injective :
    Function.Injective symplecticEmbedding := by
  intro g h e
  apply pointsLinearEquiv.injective
  exact congrArg Subtype.val e

/-- The nonzero two-dimensional rational symplectic space underlying the
modular curve. -/
noncomputable def space (p : ℕ) (hp : p.Prime) :
    SymplecticSpaceContext.{0} p hp where
  W := Fin 2 → ℚ
  psi := standardSymplecticOn ℚ
  psi_perfectAlternating := standardSymplecticOn_isPerfectAlternating ℚ

/-- The faithful modular embedding into the actual similitude group. -/
noncomputable def embedding (p : ℕ) (hp : p.Prime) :
    SymplecticEmbeddingContext.{0} p hp (rationalGroup.Points ℚ) where
  space := space p hp
  f := symplecticEmbedding
  f_injective := symplecticEmbedding_injective

/-- The two standard rational basis vectors, viewed uniformly over every
`ℤ_(p)`. -/
noncomputable def integralBasisVector (i : Fin 2) : Fin 2 → ℚ :=
  fun j => if i = j then 1 else 0

theorem integralBasisVector_zero :
    integralBasisVector 0 = ![(1 : ℚ), 0] := by
  funext i
  fin_cases i <;> simp [integralBasisVector]

theorem integralBasisVector_one :
    integralBasisVector 1 = ![(0 : ℚ), 1] := by
  funext i
  fin_cases i <;> simp [integralBasisVector]

/-- The standard rational basis remains linearly independent after restricting
scalars to `ℤ_(p)`. -/
theorem integralBasisVector_linearIndependent (p : ℕ) (hp : p.Prime) :
    LinearIndependent (IntLocalizedAt p hp) integralBasisVector := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply] at h0 h1
  fin_cases i
  · apply intLocalizedAt_algebraMap_injective p hp
    simpa [integralBasisVector] using! h0
  · apply intLocalizedAt_algebraMap_injective p hp
    simpa [integralBasisVector] using! h1

/-- The standard lattice `Z_(p)^2` inside the rational plane. -/
noncomputable def lattice (p : ℕ) (hp : p.Prime) :
    Submodule (IntLocalizedAt p hp) (space p hp).W :=
  Submodule.span (IntLocalizedAt p hp) (Set.range integralBasisVector)

theorem lattice_spans (p : ℕ) (hp : p.Prime) :
    Submodule.span ℚ (lattice p hp : Set (space p hp).W) = ⊤ := by
  change Submodule.span ℚ
    ((Submodule.span (IntLocalizedAt p hp) (Set.range integralBasisVector) :
      Submodule (IntLocalizedAt p hp) (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) = ⊤
  set P : Submodule ℚ (Fin 2 → ℚ) :=
    Submodule.span ℚ
      ((Submodule.span (IntLocalizedAt p hp) (Set.range integralBasisVector) :
        Submodule (IntLocalizedAt p hp) (Fin 2 → ℚ)) : Set (Fin 2 → ℚ))
  have he0 : ![(1 : ℚ), 0] ∈ P :=
    integralBasisVector_zero ▸
      Submodule.subset_span (Submodule.subset_span (Set.mem_range_self 0))
  have he1 : ![(0 : ℚ), 1] ∈ P :=
    integralBasisVector_one ▸
      Submodule.subset_span (Submodule.subset_span (Set.mem_range_self 1))
  refine eq_top_iff.mpr fun q _ => ?_
  rw [pi_fin2_eq_on ℚ q]
  exact P.add_mem (P.smul_mem _ he0) (P.smul_mem _ he1)

theorem lattice_isLattice (p : ℕ) (hp : p.Prime) :
    (space p hp).IsLattice (lattice p hp) where
  fg := Submodule.fg_span (Set.finite_range integralBasisVector)
  spans := lattice_spans p hp

/-- The standard integral basis of the modular lattice. -/
noncomputable def latticeBasis (p : ℕ) (hp : p.Prime) :
    Module.Basis (Fin 2) (IntLocalizedAt p hp) (lattice p hp) :=
  Module.Basis.span (integralBasisVector_linearIndependent p hp)

/-- Coordinates of an integral lattice vector in the standard basis. -/
noncomputable def latticeCoordinates (p : ℕ) (hp : p.Prime) :
    lattice p hp ≃ₗ[IntLocalizedAt p hp] (Fin 2 → IntLocalizedAt p hp) :=
  (latticeBasis p hp).equivFun

theorem latticeBasis_coe (p : ℕ) (hp : p.Prime) (i : Fin 2) :
    (latticeBasis p hp i).1 = integralBasisVector i :=
  -- Mathlib v4.31: `Basis.span_apply` now states the equality in the subtype.
  congrArg Subtype.val (Module.Basis.span_apply (integralBasisVector_linearIndependent p hp) i)

/-- The standard alternating form restricted to the integral lattice, written
in its integral coordinates. -/
noncomputable def latticeForm (p : ℕ) (hp : p.Prime) :
    LinearMap.BilinForm (IntLocalizedAt p hp) (lattice p hp) :=
  (standardSymplecticOn (IntLocalizedAt p hp)).compl₁₂
    (latticeCoordinates p hp).toLinearMap (latticeCoordinates p hp).toLinearMap

theorem latticeForm_isPerfectAlternating (p : ℕ) (hp : p.Prime) :
    IsPerfectAlternating (latticeForm p hp) :=
  (standardSymplecticOn_isPerfectAlternating (IntLocalizedAt p hp)).congr
    (latticeCoordinates p hp)

theorem lattice_value_eq_coordinates (p : ℕ) (hp : p.Prime)
    (x : lattice p hp) (j : Fin 2) :
    x.1 j = algebraMap (IntLocalizedAt p hp) ℚ ((latticeCoordinates p hp x) j) := by
  have hx := congrArg (fun z : lattice p hp => z.1 j)
    ((latticeBasis p hp).sum_equivFun x)
  change
    (∑ i, (latticeBasis p hp).equivFun x i • (latticeBasis p hp) i).1 j =
      x.1 j at hx
  symm
  rw [← hx, Fin.sum_univ_two]
  fin_cases j <;>
    simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply]
  · rw [latticeBasis_coe, latticeBasis_coe]
    change algebraMap (IntLocalizedAt p hp) ℚ ((latticeCoordinates p hp x) 0) =
      algebraMap (IntLocalizedAt p hp) ℚ ((latticeBasis p hp).equivFun x 0) *
          integralBasisVector 0 0 +
        algebraMap (IntLocalizedAt p hp) ℚ ((latticeBasis p hp).equivFun x 1) *
          integralBasisVector 1 0
    simp [latticeCoordinates, integralBasisVector]
  · rw [latticeBasis_coe, latticeBasis_coe]
    change algebraMap (IntLocalizedAt p hp) ℚ ((latticeCoordinates p hp x) 1) =
      algebraMap (IntLocalizedAt p hp) ℚ ((latticeBasis p hp).equivFun x 0) *
          integralBasisVector 0 1 +
        algebraMap (IntLocalizedAt p hp) ℚ ((latticeBasis p hp).equivFun x 1) *
          integralBasisVector 1 1
    simp [latticeCoordinates, integralBasisVector]

theorem latticeForm_compatible (p : ℕ) (hp : p.Prime)
    (x y : lattice p hp) :
    algebraMap (IntLocalizedAt p hp) ℚ (latticeForm p hp x y) =
      standardSymplecticOn ℚ x.1 y.1 := by
  rw [standardSymplecticOn_apply, latticeForm]
  change algebraMap (IntLocalizedAt p hp) ℚ
      ((latticeCoordinates p hp x) 0 * (latticeCoordinates p hp y) 1 -
        (latticeCoordinates p hp x) 1 * (latticeCoordinates p hp y) 0) = _
  rw [map_sub, map_mul, map_mul, ← lattice_value_eq_coordinates,
    ← lattice_value_eq_coordinates, ← lattice_value_eq_coordinates,
    ← lattice_value_eq_coordinates]

/-- The standard modular lattice satisfies the concrete perfectness half of
Vasiu's good-lattice definition. -/
theorem lattice_inducesPerfectForm (p : ℕ) (hp : p.Prime) :
    (space p hp).InducesPerfectFormOn (lattice p hp) :=
  ⟨latticeForm p hp, latticeForm_isPerfectAlternating p hp,
    latticeForm_compatible p hp⟩

/-- The internally constructed modular good-lattice source context.  Only the
two genuinely later goodness predicates remain external to this object. -/
noncomputable def context (p : ℕ) (hp : p.Prime) :
    GoodLatticeSourceContext.{0} p hp (rationalGroup.Points ℚ) where
  embedding := embedding p hp
  lattice := lattice p hp
  lattice_isLattice := lattice_isLattice p hp

end ModularCurveGoodLattice
end VasiuICM

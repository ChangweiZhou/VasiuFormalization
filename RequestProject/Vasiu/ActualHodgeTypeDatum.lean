import RequestProject.Vasiu.ModularCurveHodgeMorphism
import RequestProject.Vasiu.GL2SplitReductive

namespace VasiuICM

open scoped TensorProduct

namespace ActualShimura

/-- Scalar extension of a rational bilinear form on a based finite vector
space.  This is the concrete form used by the Hodge-type condition. -/
noncomputable def realScalarExtensionForm {n : ℕ}
    (psi : LinearMap.BilinForm ℚ (Fin n → ℚ)) :
    LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ
    (fun v w => ∑ i, ∑ j, v i * w j * psi (Pi.single i 1) (Pi.single j 1))
    (by
      intro v₁ v₂ w
      simp [Pi.add_apply, Finset.sum_add_distrib, add_mul])
    (by
      intro c v w
      simp [Pi.smul_apply, Finset.mul_sum, mul_assoc])
    (by
      intro v w₁ w₂
      simp [Pi.add_apply, Finset.sum_add_distrib, mul_add, add_mul])
    (by
      intro c v w
      simp [Pi.smul_apply, Finset.mul_sum, mul_assoc, mul_left_comm])

/-- The matrix by which a Hodge morphism acts at the distinguished point
`i ∈ S(R)` after a represented rational linear action. -/
noncomputable def representedHodgeMatrix
    (G : AffineGroupHopf ℚ) (n : ℕ)
    (h : AffineGroupHopf.Hom DeligneTorus.affineGroup (G.baseChange ℝ))
    (rho : AffineGroupHopf.Hom G
      (GeneralLinearCoordinate.affineGroup (Fin n) ℚ)) :
    Matrix.GeneralLinearGroup (Fin n) ℝ :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin n) ℝ
    (GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin n) ℚ ℝ ℝ
      (AffineGroupHopf.Hom.pointsMap
        (AffineGroupHopf.Hom.comp (rho.baseChange ℝ) h)
        DeligneTorus.imaginaryRealPoint))

/-- The actual Hodge-type condition for a represented symplectic
realization.  It is a definition on the constructed matrix and scalar-extended
form, not a caller-selected predicate. -/
def IsPolarizedWeightMinusOne
    (n : ℕ) (J : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (psi : LinearMap.BilinForm ℚ (Fin n → ℚ)) : Prop :=
  let JR : Module.End ℝ (Fin n → ℝ) :=
    Matrix.toLin' (J : Matrix (Fin n) (Fin n) ℝ)
  ModularCurveShimura.IsWeightMinusOneHodgeComplexStructure JR ∧
    IsPerfectAlternating psi ∧
    IsPerfectAlternating (realScalarExtensionForm psi) ∧
    (∀ v w, realScalarExtensionForm psi (JR v) (JR w) =
      realScalarExtensionForm psi v w) ∧
    (∀ v, v ≠ 0 → 0 < realScalarExtensionForm psi v (JR v))

/-- A concrete Hodge-type datum: every carrier and condition is indexed by
the actual represented group, Hodge morphism, faithful linear action, and
rational polarization. -/
structure HodgeTypeDatum where
  group : AffineGroupHopf ℚ
  /-- Only weak (root-generation) reductivity, `AffineGroupHopf.IsReductive`;
  this is not SGA 3 reductivity (see `IsSplitReductiveSGA3`). -/
  reductive : AffineGroupHopf.IsReductive group
  h : AffineGroupHopf.Hom DeligneTorus.affineGroup (group.baseChange ℝ)
  dimension : ℕ
  representation : AffineGroupHopf.Hom group
    (GeneralLinearCoordinate.affineGroup (Fin dimension) ℚ)
  representation_closed : Function.Surjective representation
  polarization : LinearMap.BilinForm ℚ (Fin dimension → ℚ)
  polarized : IsPolarizedWeightMinusOne dimension
    (representedHodgeMatrix group dimension h representation) polarization

end ActualShimura

namespace ModularCurveShimura

open ActualShimura

theorem standardSymplectic_realScalarExtension :
    realScalarExtensionForm (standardSymplecticOn ℚ) = standardSymplecticOn ℝ := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  simp [realScalarExtensionForm, standardSymplecticOn_apply, Fin.sum_univ_two]
  ring

theorem representedHodgeMatrix_identity :
    representedHodgeMatrix rationalGroup 2 h
      (AffineGroupHopf.Hom.id rationalGroup) = hImaginaryMatrix := by
  simp [representedHodgeMatrix, hImaginaryMatrix]

theorem standard_isPolarizedWeightMinusOne :
    IsPolarizedWeightMinusOne 2
      (representedHodgeMatrix rationalGroup 2 h
        (AffineGroupHopf.Hom.id rationalGroup))
      (standardSymplecticOn ℚ) := by
  rw [representedHodgeMatrix_identity]
  refine ⟨standardHodgeComplexStructure_isWeightMinusOne,
    standardSymplecticOn_isPerfectAlternating ℚ, ?_, ?_, ?_⟩
  · rw [standardSymplectic_realScalarExtension]
    exact standardSymplecticOn_isPerfectAlternating ℝ
  · simpa [standardSymplectic_realScalarExtension] using!
      standardSymplectic_hodge_invariant
  · simpa [standardSymplectic_realScalarExtension] using!
      standardSymplectic_hodge_positive

noncomputable def hodgeTypeDatum : ActualShimura.HodgeTypeDatum where
  group := rationalGroup
  reductive := GL2SplitReductive.isReductive
  h := h
  dimension := 2
  representation := AffineGroupHopf.Hom.id rationalGroup
  representation_closed := Function.surjective_id
  polarization := standardSymplecticOn ℚ
  polarized := standard_isPolarizedWeightMinusOne

end ModularCurveShimura

end VasiuICM

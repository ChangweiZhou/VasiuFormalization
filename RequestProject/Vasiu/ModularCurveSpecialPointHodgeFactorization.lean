import RequestProject.Vasiu.ModularCurveSpecialPointCentralizer

/-!
# The represented Hodge morphism factors through its exact CM centralizer

The universal matrix is a linear combination of the identity and the actual
complex structure J. At a special point it commutes with the rational witness
over the universal Deligne coordinate algebra, not just on real points.
The closed-subgroup universal property and scalar extension give the
coordinate lift; surjectivity of the inclusion's comorphism descends counit
and comultiplication compatibility.

This proves Hodge factorization. It does not by itself identify the rational
centralizer as a torus or construct reflex norms or Artin reciprocity.
-/

namespace VasiuICM.ModularCurveSpecialCentralizer
open ModularCurveShimura
open scoped TensorProduct

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ
noncomputable local instance : HopfAlgebra ℝ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℝ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

private noncomputable abbrev D := DeligneTorus.affineGroup.Coord
noncomputable local instance : Algebra ℚ D :=
  ((algebraMap ℝ D).comp (algebraMap ℚ ℝ)).toAlgebra
local instance : IsScalarTower ℚ ℝ D :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
noncomputable abbrev universalDeligneMatrix : Matrix.GeneralLinearGroup (Fin 2) D :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
    (DeligneTorus.inclusion : DeligneTorus.ambientGroup.Coord →ₐ[ℝ] D)

theorem universalDeligneMatrix_span :
    (universalDeligneMatrix : Matrix (Fin 2) (Fin 2) D) =
      universalDeligneMatrix 0 0 • (1 : Matrix (Fin 2) (Fin 2) D) +
      universalDeligneMatrix 1 0 •
        (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ D) := by
  have hs := (DeligneTorus.mem_closedSubgroup_points_iff_matrix_shape
    (DeligneTorus.inclusion : DeligneTorus.ambientGroup.Coord →ₐ[ℝ] D)).mp
    ⟨AlgHom.id ℝ D, rfl⟩
  change universalDeligneMatrix 0 0 = universalDeligneMatrix 1 1 ∧
    universalDeligneMatrix 0 1 = -universalDeligneMatrix 1 0 at hs
  rw [hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      complexUnitsToGL2, complexImaginaryUnit, complexMultiplicationMatrix, hs.1, hs.2] <;>
    -- Mathlib v4.31: `simp` leaves `algebraMap ℝ D 0` and `algebraMap ℝ D 1` unreduced.
    (try erw [(algebraMap ℝ D).map_zero]) <;>
    (try erw [(algebraMap ℝ D).map_neg]) <;>
    (try erw [(algebraMap ℝ D).map_one]) <;>
    first | rfl | exact mul_zero _ | exact zero_mul _ | exact mul_one _ |
      exact one_mul _ | (rw [mul_zero]) | (rw [mul_one]) | (erw [mul_zero]) | (erw [mul_one]) | (erw [mul_neg, mul_one]) | ring

theorem hodgeUniversalMatrix_span (J : HodgeDomain) :
    (hodgeUniversalRealGL2 J : Matrix (Fin 2) (Fin 2) D) =
      universalDeligneMatrix 0 0 • (1 : Matrix (Fin 2) (Fin 2) D) +
      universalDeligneMatrix 1 0 •
        (J.1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ D) := by
  let g := Matrix.GeneralLinearGroup.map (algebraMap ℝ D) (hodgeConjugator J.1 J.2)
  have hginv : (g : Matrix (Fin 2) (Fin 2) D) * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) D) = 1 := by
    exact congrArg (fun t : Matrix.GeneralLinearGroup (Fin 2) D =>
      (t : Matrix (Fin 2) (Fin 2) D)) (mul_inv_cancel g)
  have hj : (J.1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ D) =
      (g : Matrix (Fin 2) (Fin 2) D) *
        (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ D) *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) D) := by
    have h := congrArg (Matrix.GeneralLinearGroup.map (algebraMap ℝ D))
      (hodgeConjugator_spec J.1 J.2)
    rw [map_mul, map_mul, map_inv] at h
    exact congrArg (fun t : Matrix.GeneralLinearGroup (Fin 2) D =>
      (t : Matrix (Fin 2) (Fin 2) D)) h
  change (g : Matrix (Fin 2) (Fin 2) D) *
      (universalDeligneMatrix : Matrix (Fin 2) (Fin 2) D) *
        (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) D) = _
  conv_lhs => rw [universalDeligneMatrix_span]
  rw [mul_add, add_mul]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one]
  rw [hginv, hj]

theorem hodgeUniversalMatrix_commutes (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (hodgeUniversalRealGL2 J : Matrix (Fin 2) (Fin 2) D) *
        (witnessMatrix J hJ).map (algebraMap ℚ D) =
      (witnessMatrix J hJ).map (algebraMap ℚ D) *
        (hodgeUniversalRealGL2 J : Matrix (Fin 2) (Fin 2) D) := by
  have h := (RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes _ _).mp
    (hodgeRealPoint_mem_centralizer J hJ)
  simp only [hodgeRealPoint, MulEquiv.apply_symm_apply] at h
  change (J.1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (witnessMatrix J hJ).map (algebraMap ℚ ℝ) =
    (witnessMatrix J hJ).map (algebraMap ℚ ℝ) * J.1 at h
  have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.map (algebraMap ℝ D)) h
  simp only [Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq ℚ ℝ D] at hm
  rw [hodgeUniversalMatrix_span]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hm]

noncomputable def rationalHodgeUniversalPoint (J : HodgeDomain) :
    RationalMatrixCentralizer.ambientGroup.Points D :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ (hodgeUniversalRealGL2 J)

theorem rationalHodgeUniversalPoint_mem (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    rationalHodgeUniversalPoint J ∈ (closedSubgroup J hJ).points D := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  have he : GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (rationalHodgeUniversalPoint J) = hodgeUniversalRealGL2 J :=
    GeneralLinearCoordinate.matrixUnitOfPoint_pointOfMatrix (Fin 2) ℚ _
  rw [he]
  exact hodgeUniversalMatrix_commutes J hJ

noncomputable def rationalCentralizerHodgePoint (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (rationalTorus J hJ).Points D :=
  Classical.choose (rationalHodgeUniversalPoint_mem J hJ)

theorem rationalCentralizerHodgePoint_comp (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    (x : RationalMatrixCentralizer.ambientGroup.Coord) :
    rationalCentralizerHodgePoint J hJ (rationalInclusion J hJ x) =
      rationalHodgeUniversalPoint J x :=
  congrArg (fun q : RationalMatrixCentralizer.ambientGroup.Points D => q x)
    (Classical.choose_spec (rationalHodgeUniversalPoint_mem J hJ))

noncomputable def baseChangedHodgeHom (J : HodgeDomain) :
    AffineGroupHopf.Hom DeligneTorus.affineGroup
      (RationalMatrixCentralizer.ambientGroup.baseChange ℝ) :=
  BialgHom.comp (hodgeUniversalHom J)
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ).toBialgHom

theorem baseChangedHodgeHom_restrict (J : HodgeDomain) :
    AffineGroupHopf.pointsBaseChangeEquiv RationalMatrixCentralizer.ambientGroup ℝ D
      (baseChangedHodgeHom J : _ →ₐ[ℝ] D) = rationalHodgeUniversalPoint J := by
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change baseChangedHodgeHom J ((1 : ℝ) ⊗ₜ[ℚ]
      GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
    rationalHodgeUniversalPoint J (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)
  change hodgeUniversalAmbientPullback J
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ
      ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
    GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℚ (hodgeUniversalRealGL2 J)
      (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry, map_one, one_mul,
    GeneralLinearCoordinate.pointOfMatrix_entry]
  exact hodgeUniversalAmbientPullback_entry J i j

noncomputable def realCentralizerHodgePullback (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (realTorus J hJ).Coord →ₐ[ℝ] D :=
  (AffineGroupHopf.pointsBaseChangeEquiv (rationalTorus J hJ) ℝ D).symm
    (rationalCentralizerHodgePoint J hJ)

theorem realCentralizerHodgePullback_comp (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (realCentralizerHodgePullback J hJ).comp
      (realInclusion J hJ : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord
        →ₐ[ℝ] (realTorus J hJ).Coord) =
      (baseChangedHodgeHom J : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord
        →ₐ[ℝ] D) := by
  apply (AffineGroupHopf.pointsBaseChangeEquiv RationalMatrixCentralizer.ambientGroup ℝ D).injective
  change AffineGroupHopf.pointsBaseChangeEquiv RationalMatrixCentralizer.ambientGroup ℝ D
    (AffineGroupHopf.Hom.pointsMap ((rationalInclusion J hJ).baseChange ℝ)
      (realCentralizerHodgePullback J hJ)) = _
  rw [AffineGroupHopf.pointsBaseChangeEquiv_naturality]
  rw [realCentralizerHodgePullback, MulEquiv.apply_symm_apply, baseChangedHodgeHom_restrict]
  exact Classical.choose_spec (rationalHodgeUniversalPoint_mem J hJ)

/-- The actual Hodge morphism lifted to the scalar extension of its rational centralizer. -/
noncomputable def hodgeToRealCentralizer (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    AffineGroupHopf.Hom DeligneTorus.affineGroup (realTorus J hJ) := by
  let g := realCentralizerHodgePullback J hJ
  let i := realInclusion J hJ
  let f := baseChangedHodgeHom J
  have hcomp : g.comp (i : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord
      →ₐ[ℝ] (realTorus J hJ).Coord) =
      (f : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord →ₐ[ℝ] D) :=
    realCentralizerHodgePullback_comp J hJ
  have happ (x) : g (i x) = f x := DFunLike.congr_fun hcomp x
  have hlin : (g : (realTorus J hJ).Coord →ₗ[ℝ] D).comp
      (i : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord
        →ₗ[ℝ] (realTorus J hJ).Coord) =
      (f : (RationalMatrixCentralizer.ambientGroup.baseChange ℝ).Coord →ₗ[ℝ] D) :=
    LinearMap.ext happ
  refine BialgHom.ofAlgHom g ?_ ?_
  · ext x
    obtain ⟨y, rfl⟩ := realInclusion_isClosedImmersion J hJ x
    change Coalgebra.counit (R := ℝ) (g (i y)) = Coalgebra.counit (R := ℝ) (i y)
    rw [happ]
    exact (LinearMap.congr_fun (CoalgHomClass.counit_comp f) y).trans
      (LinearMap.congr_fun (CoalgHomClass.counit_comp i) y).symm
  · ext x
    obtain ⟨y, rfl⟩ := realInclusion_isClosedImmersion J hJ x
    change TensorProduct.map (g : _ →ₗ[ℝ] _) (g : _ →ₗ[ℝ] _)
      (Coalgebra.comul (R := ℝ) (i y)) = Coalgebra.comul (R := ℝ) (g (i y))
    have hi := LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := ℝ) i) y
    change TensorProduct.map (i : _ →ₗ[ℝ] _) (i : _ →ₗ[ℝ] _)
      (Coalgebra.comul (R := ℝ) y) = Coalgebra.comul (R := ℝ) (i y) at hi
    rw [← hi, TensorProduct.map_map, hlin, happ]
    exact LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := ℝ) f) y

/-- The represented lift recovers the exact Hodge morphism after inclusion. -/
theorem hodgeToRealCentralizer_comp (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    BialgHom.comp (hodgeToRealCentralizer J hJ) (realInclusion J hJ) = baseChangedHodgeHom J := by
  ext x
  exact DFunLike.congr_fun (realCentralizerHodgePullback_comp J hJ) x

end VasiuICM.ModularCurveSpecialCentralizer

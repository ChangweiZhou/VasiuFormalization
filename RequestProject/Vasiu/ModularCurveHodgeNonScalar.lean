import RequestProject.Vasiu.ModularCurveSpecialPointHodgeFactorization

/-!
# Non-scalar represented Hodge image

Evaluation at the actual imaginary Deligne point recovers J. Since J squares
to minus the identity over the reals, it cannot be scalar. Consequently the
represented Hodge morphism cannot factor through an identity or scalar-image
subgroup. These are mathematical nonfactorization theorems, not type tags.
-/

namespace VasiuICM.ModularCurveSpecialCentralizer
open ModularCurveShimura
open scoped TensorProduct

theorem imaginary_eval_universalDeligne (i j : Fin 2) :
    DeligneTorus.imaginaryRealPoint (universalDeligneMatrix i j) = hImaginaryMatrix i j := by
  rw [hImaginaryMatrix_eq_complexMultiplication]
  change AffineGroupHopf.Hom.pointsMap DeligneTorus.inclusion DeligneTorus.imaginaryRealPoint
    (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) = _
  rw [DeligneTorus.inclusion_imaginaryRealPoint]
  simp only [complexUnitsToRepresentedGL2RealPoints,
    GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℝ _ i j

theorem imaginary_eval_hodgeUniversal (J : HodgeDomain) (i j : Fin 2) :
    DeligneTorus.imaginaryRealPoint
      (hodgeUniversalHom J (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) = J.1 i j := by
  change DeligneTorus.imaginaryRealPoint
    (hodgeUniversalAmbientPullback J (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) = _
  rw [hodgeUniversalAmbientPullback_entry]
  have hm := congrArg (fun M : Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord => M i j)
    (hodgeUniversalMatrix_span J)
  try dsimp only at hm
  rw [hm]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  change (AffineGroupHopf.Points.toAlgHom DeligneTorus.imaginaryRealPoint)
    (universalDeligneMatrix 0 0 * (1 : Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord) i j +
      universalDeligneMatrix 1 0 * algebraMap ℝ DeligneTorus.affineGroup.Coord (J.1 i j)) = _
  rw [map_add, map_mul, map_mul, AlgHom.commutes]
  change DeligneTorus.imaginaryRealPoint (universalDeligneMatrix 0 0) * _ +
    DeligneTorus.imaginaryRealPoint (universalDeligneMatrix 1 0) * J.1 i j = _
  rw [imaginary_eval_universalDeligne, imaginary_eval_universalDeligne]
  rw [hImaginaryMatrix_eq_complexMultiplication]
  norm_num [complexUnitsToGL2, complexImaginaryUnit, complexMultiplicationMatrix]

theorem hodgeMatrix_not_scalar (J : HodgeDomain) (r : ℝ) :
    (J.1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ r • 1 := by
  intro h
  have hs := StandardModularHodgePeriod.hodgeMatrix_sq J
  rw [h, smul_mul_assoc, mul_smul_comm, one_mul] at hs
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hs
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
    Matrix.neg_apply] at he
  nlinarith [sq_nonneg r]

/-- No represented subgroup whose real image consists of scalar matrices can
contain the modular Hodge morphism. This excludes scalar and identity groups. -/
theorem no_hodgeFactor_through_scalar_image (J : HodgeDomain)
    (T : AffineGroupHopf ℝ) (ι : AffineGroupHopf.Hom T DeligneTorus.ambientGroup)
    (hscalar : ∀ t : T.Points ℝ, ∃ r : ℝ,
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
        (AffineGroupHopf.Hom.pointsMap ι t) : Matrix (Fin 2) (Fin 2) ℝ) = r • 1) :
    ¬ ∃ φ : AffineGroupHopf.Hom DeligneTorus.affineGroup T,
      BialgHom.comp φ ι = hodgeUniversalHom J := by
  rintro ⟨φ, hφ⟩
  obtain ⟨r, hr⟩ := hscalar (AffineGroupHopf.Hom.pointsMap φ DeligneTorus.imaginaryRealPoint)
  apply hodgeMatrix_not_scalar J r
  have he : (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℝ
      (AffineGroupHopf.Hom.pointsMap ι
        (AffineGroupHopf.Hom.pointsMap φ DeligneTorus.imaginaryRealPoint)) :
        Matrix (Fin 2) (Fin 2) ℝ) = J.1 := by
    ext i j
    change DeligneTorus.imaginaryRealPoint (φ (ι
      (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))) = _
    have hh := DFunLike.congr_fun hφ (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)
    rw [← BialgHom.comp_apply, hh]
    exact imaginary_eval_hodgeUniversal J i j
  exact he.symm.trans hr

/-- The identity closed subgroup used by the retired bad contract is rejected
by the actual represented Hodge factorization equation. -/
theorem no_hodgeFactor_through_identitySubgroup (J : HodgeDomain) :
    ¬ ∃ φ : AffineGroupHopf.Hom DeligneTorus.affineGroup
        (AffineGroupHopf.ClosedSubgroup.trivialSubgroup DeligneTorus.ambientGroup).toAffineGroup,
      BialgHom.comp φ
        (AffineGroupHopf.ClosedSubgroup.trivialSubgroup DeligneTorus.ambientGroup).inclusion =
          hodgeUniversalHom J := by
  apply no_hodgeFactor_through_scalar_image J
  intro t
  have ht := (AffineGroupHopf.ClosedSubgroup.mem_trivialSubgroup_points_iff
    (AffineGroupHopf.Hom.pointsMap
      (AffineGroupHopf.ClosedSubgroup.trivialSubgroup DeligneTorus.ambientGroup).inclusion t)).mp
        ⟨t, rfl⟩
  refine ⟨1, ?_⟩
  rw [ht, map_one, one_smul]
  rfl

end VasiuICM.ModularCurveSpecialCentralizer

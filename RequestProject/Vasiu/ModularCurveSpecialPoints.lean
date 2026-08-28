import RequestProject.Vasiu.ModularCurveComplexUniformization
import RequestProject.Vasiu.ModularCurveCMSpecialPair

/-!
# Special points of the modular Shimura curve

For the represented modular datum, a point of the Hodge conjugacy class is
special when its complex structure has a noncentral rational automorphism.
This is the concrete rank-two CM criterion: the rational centralizer then
contains the two-dimensional torus of the special pair.  The file proves that
this condition is invariant under rational conjugation and descends both to
the full Shimura tower and to every finite-adelic level.
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- The rational matrix representing multiplication by `i`. -/
def rationalImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![0, -1; 1, 0]

theorem rationalImaginaryMatrix_det : Matrix.det rationalImaginaryMatrix = 1 := by
  rw [Matrix.det_fin_two]
  norm_num [rationalImaginaryMatrix]

/-- The rational complex structure as an invertible matrix. -/
noncomputable def rationalImaginaryMatrixUnit :
    Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mk'' rationalImaginaryMatrix (by
    rw [rationalImaginaryMatrix_det]
    exact isUnit_one)

/-- The rational complex structure as a represented `GL₂(ℚ)` point. -/
noncomputable def rationalImaginaryPoint : RationalGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    rationalImaginaryMatrixUnit

/-- The represented diagonal embedding of a rational point is ordinary
entrywise scalar extension of its matrix. -/
theorem rationalToRealGL2_eq_map (q : RationalGL2) :
    rationalToRealGL2 q =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  simp [rationalToRealGL2,
    GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv]
  rfl

/-- The rational complex structure becomes the distinguished Hodge matrix
after extension to `ℝ`. -/
theorem rationalImaginaryPoint_toReal :
    rationalToRealGL2 rationalImaginaryPoint = hImaginaryMatrix := by
  rw [rationalToRealGL2_eq_map]
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [hImaginaryMatrix_eq_complexMultiplication]
  fin_cases i <;> fin_cases j <;>
    simp [rationalImaginaryPoint, rationalImaginaryMatrixUnit,
      rationalImaginaryMatrix, complexUnitsToGL2, complexImaginaryUnit,
      complexMultiplicationMatrix]

/-- A modular Hodge point is special when its represented complex structure
commutes with a noncentral rational automorphism.  This is the faithful
rank-two form of the torus criterion in Va3 §2.4.2; unlike rationality of the
complex-structure matrix itself, it includes all modular CM points. -/
def IsSpecialHodgePoint (J : HodgeDomain) : Prop :=
  ∃ q : RationalGL2,
    rationalToRealGL2 q * J.1 = J.1 * rationalToRealGL2 q ∧
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q ∉
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ)

/-- The distinguished rational complex structure is noncentral. -/
theorem rationalImaginaryPoint_noncentral :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        rationalImaginaryPoint ∉
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ) := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  rintro ⟨a, ha⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) ha
  simpa [rationalImaginaryPoint, rationalImaginaryMatrixUnit,
    rationalImaginaryMatrix, Matrix.scalar_apply] using h01

/-- The standard rational complex structure lies in the actual represented
matrix-shape subgroup that is the `Res_{ℚ(i)/ℚ} Gₘ` candidate in `GL₂`. -/
theorem rationalImaginaryPoint_mem_standardCMTorus :
    rationalImaginaryPoint ∈
      (ComplexMultiplicationTorus.closedSubgroup ℚ).points ℚ := by
  rw [ComplexMultiplicationTorus.mem_closedSubgroup_points_iff_matrix_shape]
  norm_num [rationalImaginaryPoint, rationalImaginaryMatrixUnit,
    rationalImaginaryMatrix]

/-- The actual rational point of the represented standard CM torus mapping
to multiplication by `i` in represented `GL₂`. -/
theorem exists_standardCMTorusImaginaryPoint :
    ∃ t : (ComplexMultiplicationTorus.affineGroup ℚ).Points ℚ,
      AffineGroupHopf.Hom.pointsMap
          (ComplexMultiplicationTorus.inclusion ℚ) t =
        rationalImaginaryPoint :=
  rationalImaginaryPoint_mem_standardCMTorus

/-- The distinguished modular Hodge point is special. -/
theorem hImaginaryMatrix_isSpecialHodgePoint :
    IsSpecialHodgePoint
      ⟨hImaginaryMatrix, hImaginaryMatrix_mem_hodgeConjugacyClass⟩ := by
  refine ⟨rationalImaginaryPoint, ?_, rationalImaginaryPoint_noncentral⟩
  rw [rationalImaginaryPoint_toReal]

/-- Specialness is preserved by rational conjugation. -/
theorem isSpecialHodgePoint_conjugation
    {J : HodgeDomain} (hJ : IsSpecialHodgePoint J) (q : RationalGL2) :
    IsSpecialHodgePoint
      ⟨rationalToRealGL2 q * J.1 * (rationalToRealGL2 q)⁻¹,
        hodgeConjugacyClass_conjugation_stable J.2 (rationalToRealGL2 q)⟩ := by
  obtain ⟨a, hcomm, ha⟩ := hJ
  refine ⟨q * a * q⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv]
    change
      (rationalToRealGL2 q * rationalToRealGL2 a *
          (rationalToRealGL2 q)⁻¹) *
          (rationalToRealGL2 q * J.1 * (rationalToRealGL2 q)⁻¹) =
        (rationalToRealGL2 q * J.1 * (rationalToRealGL2 q)⁻¹) *
          (rationalToRealGL2 q * rationalToRealGL2 a *
            (rationalToRealGL2 q)⁻¹)
    calc
      _ = rationalToRealGL2 q * (rationalToRealGL2 a * J.1) *
          (rationalToRealGL2 q)⁻¹ := by group
      _ = rationalToRealGL2 q * (J.1 * rationalToRealGL2 a) *
          (rationalToRealGL2 q)⁻¹ := by rw [hcomm]
      _ = _ := by group
  · intro hcenter
    apply ha
    change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (q * a * q⁻¹) ∈
      Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ) at hcenter
    rw [map_mul, map_mul, map_inv] at hcenter
    rw [Subgroup.mem_center_iff] at hcenter ⊢
    intro g
    let Q := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q
    have h := hcenter (Q * g * Q⁻¹)
    have h' := congrArg (fun x => Q⁻¹ * x * Q) h
    dsimp [Q] at h'
    group at h'
    exact h'

/-- The forward invariance statement needed to descend the CM condition. -/
theorem isSpecialHodgePoint_of_rel
    (K : Subgroup FiniteAdelicGL2) {x y : ComplexUniformizationPairs}
    (hxy : ComplexUniformizationRel K x y)
    (hx : IsSpecialHodgePoint x.1) : IsSpecialHodgePoint y.1 := by
  obtain ⟨q, k, hX, hA⟩ := hxy
  have hy : y.1 =
      ⟨rationalToRealGL2 q * x.1.1 * (rationalToRealGL2 q)⁻¹,
        hodgeConjugacyClass_conjugation_stable x.1.2
          (rationalToRealGL2 q)⟩ := by
    exact Subtype.ext hX
  rw [hy]
  exact isSpecialHodgePoint_conjugation hx q

/-- The CM condition is constant on each double-quotient class. -/
theorem isSpecialHodgePoint_iff_of_rel
    (K : Subgroup FiniteAdelicGL2) {x y : ComplexUniformizationPairs}
    (hxy : ComplexUniformizationRel K x y) :
    IsSpecialHodgePoint x.1 ↔ IsSpecialHodgePoint y.1 :=
  ⟨isSpecialHodgePoint_of_rel K hxy,
    isSpecialHodgePoint_of_rel K (complexUniformizationRel_symm K hxy)⟩

/-- The descended special-point predicate on the actual modular double
quotient. -/
def IsSpecialPoint (K : Subgroup FiniteAdelicGL2) :
    ComplexShimuraPoints K → Prop :=
  Quotient.lift (fun x => IsSpecialHodgePoint x.1) (fun _ _ h =>
    propext (isSpecialHodgePoint_iff_of_rel K h))

/-- The class of the distinguished Hodge matrix and identity finite adele. -/
noncomputable def standardSpecialPoint (K : Subgroup FiniteAdelicGL2) :
    ComplexShimuraPoints K :=
  Quotient.mk (complexUniformizationSetoid K)
    (⟨hImaginaryMatrix, hImaginaryMatrix_mem_hodgeConjugacyClass⟩, 1)

theorem standardSpecialPoint_isSpecial (K : Subgroup FiniteAdelicGL2) :
    IsSpecialPoint K (standardSpecialPoint K) := by
  exact hImaginaryMatrix_isSpecialHodgePoint

/-! ## Special points on the full Shimura tower -/

theorem isSpecialHodgePoint_of_fullRel
    {x y : ComplexUniformizationPairs}
    (hxy : FullComplexUniformizationRel x y)
    (hx : IsSpecialHodgePoint x.1) : IsSpecialHodgePoint y.1 := by
  obtain ⟨q, hX, hA⟩ := hxy
  have hy : y.1 =
      ⟨rationalToRealGL2 q * x.1.1 * (rationalToRealGL2 q)⁻¹,
        hodgeConjugacyClass_conjugation_stable x.1.2
          (rationalToRealGL2 q)⟩ := by
    exact Subtype.ext hX
  rw [hy]
  exact isSpecialHodgePoint_conjugation hx q

theorem isSpecialHodgePoint_iff_of_fullRel
    {x y : ComplexUniformizationPairs}
    (hxy : FullComplexUniformizationRel x y) :
    IsSpecialHodgePoint x.1 ↔ IsSpecialHodgePoint y.1 :=
  ⟨isSpecialHodgePoint_of_fullRel hxy,
    isSpecialHodgePoint_of_fullRel (fullComplexUniformizationRel_symm hxy)⟩

/-- The descended special-point predicate on the actual full modular Shimura
tower.  This is the carrier on which Va3 §2.8 states reciprocity. -/
def IsSpecialTowerPoint : ComplexShimuraTowerPoints → Prop :=
  Quotient.lift (fun x => IsSpecialHodgePoint x.1) (fun _ _ h =>
    propext (isSpecialHodgePoint_iff_of_fullRel h))

/-- The distinguished special point on the full modular tower. -/
noncomputable def standardSpecialTowerPoint : ComplexShimuraTowerPoints :=
  Quotient.mk fullComplexUniformizationSetoid
    (⟨hImaginaryMatrix, hImaginaryMatrix_mem_hodgeConjugacyClass⟩, 1)

theorem standardSpecialTowerPoint_isSpecial :
    IsSpecialTowerPoint standardSpecialTowerPoint := by
  exact hImaginaryMatrix_isSpecialHodgePoint

/-- Projection from the full tower to any level preserves specialness. -/
theorem towerToLevel_isSpecial
    (K : Subgroup FiniteAdelicGL2) (x : ComplexShimuraTowerPoints)
    (hx : IsSpecialTowerPoint x) : IsSpecialPoint K (towerToLevel K x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact hx

@[simp] theorem towerToLevel_standardSpecialTowerPoint
    (K : Subgroup FiniteAdelicGL2) :
    towerToLevel K standardSpecialTowerPoint = standardSpecialPoint K := rfl

end ModularCurveShimura
end VasiuICM

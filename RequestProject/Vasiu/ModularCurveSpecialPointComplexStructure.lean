import RequestProject.Vasiu.ModularCurveSpecialPointTorus

/-!
# The CM torus at a special point is a real form of the Deligne torus

`ModularCurveSpecialPointTorus` proves that the centralizer of the witness `Q`
of a represented modular special Hodge point is, over every commutative
`ℚ`-algebra, the rank-two commutative algebra spanned by `1` and `Q`.  This
module identifies its **real** fibre.

The discriminant of the witness is negative
(`ModularCurveShimura.specialWitnessDiscriminant_neg`), so the traceless part of
`Q`, normalized by `√(4·det − tr²)/2`, is a real matrix squaring to `−1`:

* `RealQuadraticMatrix.complexUnit_mul_self` — `I₀ · I₀ = −1`;
* `ModularCurveSpecialComplexStructure.complexAlgHom` — the induced `ℝ`-algebra
  map `ℂ → M₂(ℝ)`, injective because `ℂ` is a field;
* `complexAlgHom_range` — its image is exactly the commutant of the witness over
  `ℝ`.  So the real points of the CM torus at the special point are the units of
  a copy of `ℂ`: the torus is a real form of the Deligne torus
  `Res_{ℂ/ℝ} 𝔾ₘ`, not merely some commutative subgroup.
* `hodgeMatrix_eq_complexUnit_or_neg` — the Hodge complex structure of the point
  is `±I₀`.  Since it commutes with the witness it lies in that copy of `ℂ`, and
  the only square roots of `−1` there are `±i`.  The point is therefore
  determined, up to conjugation, by its CM torus, which is the statement needed
  before a special-pair reciprocity datum can be attached to an arbitrary
  special point rather than to the single point `√-1`.
-/

namespace VasiuICM

namespace RealQuadraticMatrix

open Matrix

variable (R : Matrix (Fin 2) (Fin 2) ℝ)

/-- Half the width of the imaginary axis of a real `2 × 2` matrix with negative
characteristic discriminant: `√(4·det − tr²)/2`. -/
noncomputable def imaginaryScale : ℝ :=
  Real.sqrt (4 * Matrix.det R - (Matrix.trace R) ^ 2) / 2

theorem imaginaryScale_pos (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    0 < imaginaryScale R := by
  have hpos : 0 < 4 * Matrix.det R - (Matrix.trace R) ^ 2 := by linarith
  have hs := Real.sqrt_pos.mpr hpos
  simp only [imaginaryScale]
  linarith

theorem imaginaryScale_sq (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    (imaginaryScale R) ^ 2 = Matrix.det R - (Matrix.trace R) ^ 2 / 4 := by
  have hnn : 0 ≤ 4 * Matrix.det R - (Matrix.trace R) ^ 2 := by linarith
  rw [imaginaryScale, div_pow, Real.sq_sqrt hnn]
  ring

/-- Cayley–Hamilton in rank two. -/
theorem mul_self_eq (R : Matrix (Fin 2) (Fin 2) ℝ) :
    R * R = (Matrix.trace R) • R - (Matrix.det R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h := Matrix.aeval_self_charpoly R
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
  have h1 : R ^ 2 - (Matrix.trace R) • R +
      (Matrix.det R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using! h
  rw [pow_two] at h1
  linear_combination (norm := module) h1

/-- The normalized traceless part of a real `2 × 2` matrix with negative
characteristic discriminant.  It squares to `-1`. -/
noncomputable def complexUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  (imaginaryScale R)⁻¹ •
    (R - (Matrix.trace R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- **The normalized traceless part is a complex structure.** -/
theorem complexUnit_mul_self (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    complexUnit R * complexUnit R = -1 := by
  have hs : 0 < imaginaryScale R := imaginaryScale_pos R h
  have hsq := imaginaryScale_sq R h
  have hcay := mul_self_eq R
  have hmid : (R - (Matrix.trace R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (R - (Matrix.trace R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      = ((Matrix.trace R) ^ 2 / 4 - Matrix.det R) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp only [sub_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hcay]
    module
  rw [complexUnit, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hmid, smul_smul]
  have hval : (imaginaryScale R)⁻¹ * (imaginaryScale R)⁻¹ *
      ((Matrix.trace R) ^ 2 / 4 - Matrix.det R) = -1 := by
    have hne : imaginaryScale R ≠ 0 := ne_of_gt hs
    field_simp
    nlinarith [hsq]
  rw [hval]
  simp

/-- The matrix is recovered from its trace and its normalized traceless part. -/
theorem eq_smul_complexUnit (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    R = (Matrix.trace R / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (imaginaryScale R) • complexUnit R := by
  have hne : imaginaryScale R ≠ 0 := ne_of_gt (imaginaryScale_pos R h)
  rw [complexUnit, smul_smul, mul_inv_cancel₀ hne, one_smul]
  abel

/-- The `ℝ`-algebra map `ℂ → M₂(ℝ)` sending `i` to the normalized traceless
part. -/
noncomputable def complexAlgHom (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Complex.lift ⟨complexUnit R, complexUnit_mul_self R h⟩

theorem complexAlgHom_apply (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) (z : ℂ) :
    complexAlgHom R h z =
      z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • complexUnit R := by
  rw [complexAlgHom]
  simp [Complex.lift_apply, Algebra.algebraMap_eq_smul_one]

theorem complexAlgHom_injective (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0) :
    Function.Injective (complexAlgHom R h) :=
  (complexAlgHom R h).toRingHom.injective

/-- **The image of `ℂ` is the commutant.**  If the commutant of `R` over `ℝ` is
the span of `1` and `R`, then it is exactly the image of the complex structure
map: the real fibre of the centralizer is a copy of `ℂ`. -/
theorem complexAlgHom_range (h : (Matrix.trace R) ^ 2 - 4 * Matrix.det R < 0)
    (hspan : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      M * R = R * M ↔ ∃ u v : ℝ, M = u • (1 : Matrix (Fin 2) (Fin 2) ℝ) + v • R) :
    Set.range (complexAlgHom R h) =
      {M : Matrix (Fin 2) (Fin 2) ℝ | M * R = R * M} := by
  have hne : imaginaryScale R ≠ 0 := ne_of_gt (imaginaryScale_pos R h)
  ext M
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, rfl⟩
    rw [hspan]
    refine ⟨z.re - z.im * ((imaginaryScale R)⁻¹ * (Matrix.trace R / 2)),
      z.im * (imaginaryScale R)⁻¹, ?_⟩
    rw [complexAlgHom_apply, complexUnit, smul_sub, smul_smul]
    module
  · intro hM
    obtain ⟨u, v, rfl⟩ := (hspan M).mp hM
    refine ⟨⟨u + v * (Matrix.trace R / 2), v * imaginaryScale R⟩, ?_⟩
    rw [complexAlgHom_apply]
    show (u + v * (Matrix.trace R / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (v * imaginaryScale R) • complexUnit R = u • (1 : Matrix (Fin 2) (Fin 2) ℝ) + v • R
    conv_rhs => rw [eq_smul_complexUnit R h]
    module

end RealQuadraticMatrix

namespace ModularCurveSpecialComplexStructure

open ModularCurveShimura ModularCurveSpecialCentralizer

variable (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)

/-- The witness matrix of a special point, read over `ℝ`. -/
noncomputable def realWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  (witnessMatrix J hJ).map (algebraMap ℚ ℝ)

theorem realWitness_trace :
    Matrix.trace (realWitness J hJ) = ((Matrix.trace (witnessMatrix J hJ) : ℚ) : ℝ) := by
  simp [realWitness, Matrix.trace_fin_two, Matrix.map_apply]

theorem realWitness_det :
    Matrix.det (realWitness J hJ) = ((Matrix.det (witnessMatrix J hJ) : ℚ) : ℝ) := by
  simp [realWitness, Matrix.det_fin_two, Matrix.map_apply]

/-- The real witness has negative characteristic discriminant. -/
theorem realWitness_discriminant_neg :
    (Matrix.trace (realWitness J hJ)) ^ 2 - 4 * Matrix.det (realWitness J hJ) < 0 := by
  have hQ := specialWitnessDiscriminant_neg J (specialWitness J hJ)
    (specialWitness_commutes J hJ) (specialWitness_noncentral J hJ)
  have hQ' : (Matrix.trace (witnessMatrix J hJ)) ^ 2 -
      4 * Matrix.det (witnessMatrix J hJ) < 0 := hQ
  rw [realWitness_trace, realWitness_det]
  exact_mod_cast hQ'

/-- The complex structure attached to a special point: the normalized traceless
part of its witness. -/
noncomputable def complexUnit : Matrix (Fin 2) (Fin 2) ℝ :=
  RealQuadraticMatrix.complexUnit (realWitness J hJ)

theorem complexUnit_mul_self : complexUnit J hJ * complexUnit J hJ = -1 :=
  RealQuadraticMatrix.complexUnit_mul_self _ (realWitness_discriminant_neg J hJ)

/-- **The CM field of a special point acts on the real plane**: an injective
`ℝ`-algebra map `ℂ → M₂(ℝ)`. -/
noncomputable def complexAlgHom : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  RealQuadraticMatrix.complexAlgHom _ (realWitness_discriminant_neg J hJ)

theorem complexAlgHom_injective : Function.Injective (complexAlgHom J hJ) :=
  RealQuadraticMatrix.complexAlgHom_injective _ (realWitness_discriminant_neg J hJ)

/-- **The real fibre of the CM torus at a special point is a copy of `ℂ`**: the
commutant of the witness over `ℝ` is exactly the image of `ℂ`. -/
theorem complexAlgHom_range :
    Set.range (complexAlgHom J hJ) =
      {M : Matrix (Fin 2) (Fin 2) ℝ | M * realWitness J hJ = realWitness J hJ * M} :=
  RealQuadraticMatrix.complexAlgHom_range _ (realWitness_discriminant_neg J hJ)
    (fun M => RationalMatrixCentralizer.commute_iff_mem_span _
      (witnessMatrix_nonscalar J hJ) M)

/-- The Hodge complex structure of the point commutes with its witness. -/
theorem hodgeMatrix_commute :
    (J.1 : Matrix (Fin 2) (Fin 2) ℝ) * realWitness J hJ =
      realWitness J hJ * (J.1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hcomm := specialWitness_commutes J hJ
  have hmap : ((rationalToRealGL2 (specialWitness J hJ) : RealGL2) :
      Matrix (Fin 2) (Fin 2) ℝ) = realWitness J hJ := by
    rw [rationalToRealGL2_eq_map]
    rfl
  have hM := congrArg (fun g : RealGL2 => (g : Matrix (Fin 2) (Fin 2) ℝ)) hcomm
  simp only [Matrix.GeneralLinearGroup.coe_mul, hmap] at hM
  exact hM.symm

/-- **The Hodge structure of a special point is `±I₀`.**  It commutes with the
witness, hence lies in the copy of `ℂ` cut out by the CM torus, and the only
square roots of `-1` there are `±i`. -/
theorem hodgeMatrix_eq_complexUnit_or_neg :
    (J.1 : Matrix (Fin 2) (Fin 2) ℝ) = complexUnit J hJ ∨
      (J.1 : Matrix (Fin 2) (Fin 2) ℝ) = -complexUnit J hJ := by
  have hmem : (J.1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Set.range (complexAlgHom J hJ) := by
    rw [complexAlgHom_range]
    exact hodgeMatrix_commute J hJ
  obtain ⟨z, hz⟩ := hmem
  have hsq := StandardModularHodgePeriod.hodgeMatrix_sq J
  rw [← hz, ← map_mul] at hsq
  have hzz : z * z = -1 := by
    apply complexAlgHom_injective J hJ
    rw [hsq, map_neg, map_one]
  have hz2 : z = Complex.I ∨ z = -Complex.I := by
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hfac : (z - Complex.I) * (z + Complex.I) = 0 := by linear_combination hzz - hI
    rcases mul_eq_zero.mp hfac with hroot | hroot
    · exact Or.inl (by linear_combination hroot)
    · exact Or.inr (by linear_combination hroot)
  rcases hz2 with rfl | rfl
  · left
    rw [← hz]
    simp only [complexAlgHom, RealQuadraticMatrix.complexAlgHom_apply, complexUnit]
    simp
  · right
    rw [← hz]
    simp only [complexAlgHom, RealQuadraticMatrix.complexAlgHom_apply, complexUnit]
    simp

end ModularCurveSpecialComplexStructure

end VasiuICM

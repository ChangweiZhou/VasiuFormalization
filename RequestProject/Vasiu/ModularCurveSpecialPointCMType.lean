import RequestProject.Vasiu.ModularCurveSpecialPointComplexStructure

/-!
# The CM type of a modular special point

At a represented modular special Hodge point `J` the selected rational witness
`Q` has negative characteristic discriminant, so its characteristic quadratic
has a distinguished complex root in the upper half plane,

`cmRoot = tr Q / 2 + i · √(4 det Q − (tr Q)²) / 2`.

Sending the canonical generator of the CM field of the point to that root gives
an embedding

`cmEmbedding : SpecialQuadraticField J hJ →ₐ[ℚ] ℂ`

of the CM field into the complex numbers, i.e. the **CM type** of the point.  It
is injective, and it is compatible with the two matrix actions already
constructed: applying the real complex structure of the point to the image of
`x` gives exactly the real matrix by which `x` acts
(`complexAlgHom_cmEmbedding`).  So the rational action of the CM field on the
plane, the complex structure of the point, and the complex embedding of the CM
field are one and the same datum.
-/

namespace VasiuICM

namespace ModularCurveSpecialCMType

open ModularCurveShimura ModularCurveSpecialCentralizer
  ModularCurveSpecialComplexStructure

open scoped Polynomial

variable (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)

/-- The distinguished complex root of the characteristic quadratic of the
witness of a special point: its real part is half the trace, its imaginary part
is the positive normalization scale. -/
noncomputable def cmRoot : ℂ :=
  ⟨Matrix.trace (realWitness J hJ) / 2,
    RealQuadraticMatrix.imaginaryScale (realWitness J hJ)⟩

theorem cmRoot_im_pos : 0 < (cmRoot J hJ).im :=
  RealQuadraticMatrix.imaginaryScale_pos _ (realWitness_discriminant_neg J hJ)

/-- The distinguished complex number is a root of the characteristic quadratic
of the witness. -/
theorem cmRoot_isRoot :
    (Polynomial.aeval (cmRoot J hJ))
        (specialWitnessPolynomial (specialWitness J hJ)) = 0 := by
  set t : ℝ := Matrix.trace (realWitness J hJ) with ht
  set d : ℝ := Matrix.det (realWitness J hJ) with hd
  set s : ℝ := RealQuadraticMatrix.imaginaryScale (realWitness J hJ) with hs
  have hs2 : s ^ 2 = d - t ^ 2 / 4 :=
    RealQuadraticMatrix.imaginaryScale_sq _ (realWitness_discriminant_neg J hJ)
  have hcast : ∀ q : ℚ, (algebraMap ℚ ℂ) q = ((q : ℝ) : ℂ) := by
    intro q; simp [Complex.ofReal_ratCast]
  have hQ : ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (specialWitness J hJ) : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) = witnessMatrix J hJ := rfl
  simp only [specialWitnessPolynomial, map_add, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, map_neg, map_one, one_mul, hcast, hQ]
  rw [← realWitness_trace J hJ, ← realWitness_det J hJ, ← ht, ← hd]
  apply Complex.ext <;>
    simp only [cmRoot, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, pow_two,
      Complex.zero_re, Complex.zero_im] <;>
    nlinarith [hs2]

/-- **The CM type of a special point**: the embedding of its CM field into `ℂ`
sending the canonical generator to the distinguished root. -/
noncomputable def cmEmbedding : SpecialQuadraticField J hJ →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ ℂ) (cmRoot J hJ) (cmRoot_isRoot J hJ)

@[simp]
theorem cmEmbedding_root :
    cmEmbedding J hJ (AdjoinRoot.root _) = cmRoot J hJ :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem cmEmbedding_injective : Function.Injective (cmEmbedding J hJ) :=
  (cmEmbedding J hJ).toRingHom.injective

/-- The complex structure of the point carries the distinguished root to the
witness. -/
theorem complexAlgHom_cmRoot :
    complexAlgHom J hJ (cmRoot J hJ) = realWitness J hJ := by
  rw [complexAlgHom, RealQuadraticMatrix.complexAlgHom_apply]
  exact (RealQuadraticMatrix.eq_smul_complexUnit _ (realWitness_discriminant_neg J hJ)).symm

/-- **The three descriptions of the CM action agree.**  The real matrix by which
an element of the CM field acts is the image, under the complex structure of the
point, of its complex embedding. -/
theorem complexAlgHom_cmEmbedding (x : SpecialQuadraticField J hJ) :
    complexAlgHom J hJ (cmEmbedding J hJ x) =
      (specialQuadraticFieldAlgHom J hJ x).map (algebraMap ℚ ℝ) := by
  have key :
      ((complexAlgHom J hJ).restrictScalars ℚ).comp (cmEmbedding J hJ) =
        (((Algebra.ofId ℚ ℝ).mapMatrix :
            Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℝ)).comp
          (specialQuadraticFieldAlgHom J hJ) := by
    apply AdjoinRoot.algHom_ext
    show complexAlgHom J hJ (cmEmbedding J hJ (AdjoinRoot.root _)) =
      (Algebra.ofId ℚ ℝ).mapMatrix
        (specialQuadraticFieldAlgHom J hJ (AdjoinRoot.root _))
    rw [cmEmbedding_root, complexAlgHom_cmRoot]
    show realWitness J hJ = (Algebra.ofId ℚ ℝ).mapMatrix
      (Polynomial.aeval (witnessMatrix J hJ) Polynomial.X)
    rw [Polynomial.aeval_X]
    rfl
  exact congrArg (fun f : SpecialQuadraticField J hJ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℝ => f x) key

end ModularCurveSpecialCMType

end VasiuICM

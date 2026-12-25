import RequestProject.Vasiu.ModularCurveSpecialPoints
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.MatrixAlgebra

/-! # CM points of the modular Shimura datum with their quadratic field

Roadmap step 3. A special point of `(GL₂, H^±)` is a complex structure `J` on `ℝ²` for which some
quadratic field `E ⊂ M₂(ℚ)` acts `ℂ`-linearly. `ModularCMPoint` records `E`, its action on `ℚ²`,
and the embedding `E → ℂ` by which `E` acts on `(ℝ², J)`; that embedding is the first projection of
the cocharacter `μ` of the special pair, so `E ⊂ ℂ` is the reflex field of the pair and the reflex
norm is the inclusion `(E ⊗ 𝔸_f)ˣ → GL₂(𝔸_f)`, here `ModularCMPoint.adelicAction`.
(Milne, *Introduction to Shimura varieties*, Example 12.4 and (60).)

* `ModularCMPoint.isSpecialHodgePoint`: the point is special in the sense already used here;
* `ModularCMPoint.embedding_not_real`: the field is imaginary (this is not assumed).
-/

noncomputable section

open TensorProduct

namespace VasiuICM.ModularCurveShimura

/-- A special point `J` of the modular datum with its quadratic field `E`, the action of `E` on
`ℚ²` and the embedding `E → ℂ` through which `E` acts on the complex line `(ℝ², J)`. -/
structure ModularCMPoint where
  /-- The quadratic field. -/
  E : Type
  [field : Field E]
  [numberField : NumberField E]
  finrank_eq : Module.finrank ℚ E = 2
  /-- The embedding by which `E` acts on `(ℝ², J)`. -/
  embedding : E →+* ℂ
  /-- The action of `E` on `ℚ²`. -/
  action : E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ
  /-- The point of the Hodge domain. -/
  J : HodgeDomain
  /-- `e` acts on `ℝ²` as `embedding e` does through the complex structure `J`. -/
  compatible : ∀ e : E, (action e).map (algebraMap ℚ ℝ) =
    (embedding e).re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (embedding e).im • (J.1 : Matrix (Fin 2) (Fin 2) ℝ)

namespace ModularCMPoint

attribute [instance] ModularCMPoint.field ModularCMPoint.numberField

variable (P : ModularCMPoint)

/-- An element outside `ℚ` does not act by a rational scalar. -/
theorem action_ne_scalar {e : P.E} (he : e ∉ (algebraMap ℚ P.E).range) (q : ℚ) :
    P.action e ≠ algebraMap ℚ _ q := by
  intro h
  apply he
  refine ⟨q, P.action.toRingHom.injective ?_⟩
  exact (P.action.commutes q).trans h.symm

theorem exists_not_mem_range : ∃ e : P.E, e ∉ (algebraMap ℚ P.E).range := by
  by_contra h
  push Not at h
  have hs : Function.Surjective (algebraMap ℚ P.E) := h
  have h1 : Module.finrank ℚ P.E = 1 := by
    rw [← Module.finrank_self ℚ]
    exact (LinearEquiv.ofBijective (Algebra.linearMap ℚ P.E)
      ⟨(algebraMap ℚ P.E).injective, hs⟩).finrank_eq.symm
  have := P.finrank_eq
  omega

/-- The quadratic field of a special point is imaginary: an element outside `ℚ` has non-real
image. -/
theorem embedding_not_real {e : P.E} (he : e ∉ (algebraMap ℚ P.E).range) :
    (P.embedding e).im ≠ 0 := by
  intro h
  have hc := P.compatible e
  rw [h, zero_smul, add_zero] at hc
  have h00 := congrFun (congrFun hc 0) 0
  have h11 := congrFun (congrFun hc 1) 1
  have h01 := congrFun (congrFun hc 0) 1
  have h10 := congrFun (congrFun hc 1) 0
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, eq_ratCast, smul_eq_mul]
    at h00 h11 h01 h10
  norm_num at h00 h11 h01 h10
  refine P.action_ne_scalar he (P.action e 0 0) ?_
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.algebraMap_matrix_apply]
  · simpa [Matrix.algebraMap_matrix_apply] using h01
  · simpa [Matrix.algebraMap_matrix_apply] using h10
  · simp only [Matrix.algebraMap_matrix_apply]
    have : ((P.action e 1 1 : ℚ) : ℝ) = (P.action e 0 0 : ℚ) := h11.trans h00.symm
    simpa using this

/-- The invertible matrix by which a nonzero element acts, as a rational point of `GL₂`. -/
def rationalPoint (e : P.Eˣ) : RationalGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
    (Units.map P.action.toRingHom.toMonoidHom e)

/-- The point underlying a `ModularCMPoint` is special. -/
theorem isSpecialHodgePoint : IsSpecialHodgePoint P.J := by
  obtain ⟨e, he⟩ := P.exists_not_mem_range
  have he0 : e ≠ 0 := fun h => he ⟨0, by rw [h, map_zero]⟩
  refine ⟨P.rationalPoint (Units.mk0 e he0), ?_, ?_⟩
  · rw [rationalToRealGL2_eq_map]
    apply Units.ext
    have hm : ((Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (P.rationalPoint (Units.mk0 e he0))) : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
          Matrix (Fin 2) (Fin 2) ℝ) = (P.action e).map (algebraMap ℚ ℝ) := by
      rw [rationalPoint, MulEquiv.apply_symm_apply]
      rfl
    rw [Units.val_mul, Units.val_mul, hm, P.compatible e]
    simp [add_mul, mul_add]
  · rw [rationalPoint, MulEquiv.apply_symm_apply,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    rintro ⟨q, hq⟩
    refine P.action_ne_scalar he q ?_
    rw [Matrix.algebraMap_eq_diagonal]
    exact hq.symm

/-- The action of `𝔸_f ⊗ E` on `𝔸_f²`. -/
def adelicActionHom : FiniteAdeles ⊗[ℚ] P.E →ₐ[ℚ] Matrix (Fin 2) (Fin 2) FiniteAdeles :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId FiniteAdeles (Matrix (Fin 2) (Fin 2) FiniteAdeles)).restrictScalars ℚ)
    ((Algebra.ofId ℚ FiniteAdeles).mapMatrix.comp P.action)
    (fun a _ => Algebra.commute_algebraMap_left a _)

/-- **The reflex norm of the special pair on finite adeles**: the inclusion of the torus
`(𝔸_f ⊗ E)ˣ` in `GL₂(𝔸_f)`. -/
def adelicAction : (FiniteAdeles ⊗[ℚ] P.E)ˣ →* FiniteAdelicGL2 :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm.toMonoidHom.comp
    (Units.map P.adelicActionHom.toRingHom.toMonoidHom)

end ModularCMPoint

end VasiuICM.ModularCurveShimura
#print axioms VasiuICM.ModularCurveShimura.ModularCMPoint.isSpecialHodgePoint
#print axioms VasiuICM.ModularCurveShimura.ModularCMPoint.embedding_not_real
#print axioms VasiuICM.ModularCurveShimura.ModularCMPoint.adelicAction

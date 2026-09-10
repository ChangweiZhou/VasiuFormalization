import RequestProject.Vasiu.GL2AdjointGroup

/-!
# Explicit entries of the adjoint representation of `GL₂`

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §2.2 "Three tensors for the derived
  group" and `\begin{proposition}[Lie recovery]` (`prop:lie-recovery`): the
  adjoint action of a reductive group on its Lie algebra is the mechanism by
  which the adjoint group is recovered; in the modular (type `A₁`) case of this
  repository that action is `GL₂ → GL(𝔰𝔩₂) = GL₃`, constructed in
  `RequestProject/Vasiu/GL2AdjointGroup.lean`.
* The same adjoint action underlies the central isogeny `G₁^der → G^der` of
  `\begin{proposition}[Good Hodge cover]` (`prop:good-cover`, §6.3) and
  `\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`, §1.2).

This file computes that action explicitly: for a `2 × 2` invertible matrix `g`
over any commutative ring, the nine entries of the matrix of conjugation on
`𝔰𝔩₂`, in the basis `(h, e, f)` fixed by `sl2CoordLinearEquiv`, multiplied by
`det g`, are the quadratic expressions

```text
        ad + bc     -ac      bd
        -2ab        a²      -b²
         2cd        -c²      d²
```

in the entries `a = g₀₀`, `b = g₀₁`, `c = g₁₀`, `d = g₁₁`.  Multiplying by the
determinant is what makes the statement polynomial: the adjoint entries
themselves are these quadratics divided by `det g`.

Main declarations.

* `det_smul_inv_eq_adjugate` — `det g • g⁻¹ = adj g` for an invertible matrix;
* `conj_entry_mul_det` — clearing the denominator in a conjugation entry;
* `conj_coord_mul_det` — the same in the chosen coordinates of `𝔰𝔩₂`;
* `sl2Basis_matrix_val` — the three basis matrices `h`, `e`, `f`;
* `representation_mul_det` — the nine entry formulas.

No `sorry`, no new axiom.
-/

namespace VasiuICM
namespace GL2Adjoint

variable {R : Type} [CommRing R]

/-- **`det g • g⁻¹ = adj g`** for an invertible `2 × 2` matrix.

This is the elementary identity used to clear the determinant out of the
conjugation action of `GL₂` on `𝔰𝔩₂` (§2.2 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem det_smul_inv_eq_adjugate (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    (Matrix.det (g : Matrix (Fin 2) (Fin 2) R)) •
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) R) := by
  have hdet : IsUnit (Matrix.det (g : Matrix (Fin 2) (Fin 2) R)) :=
    (Matrix.GeneralLinearGroup.det g).isUnit
  have hcoe : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = (g : Matrix (Fin 2) (Fin 2) R)⁻¹ := by simp
  rw [hcoe, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hdet, one_smul]

/-- **Clearing the determinant in an entry of `g X g⁻¹`.** -/
theorem conj_entry_mul_det (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (X : Matrix (Fin 2) (Fin 2) R) (p q : Fin 2) :
    ((g : Matrix (Fin 2) (Fin 2) R) * X *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)) p q *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) R)
      = ((g : Matrix (Fin 2) (Fin 2) R) * X *
          Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) R)) p q := by
  rw [← det_smul_inv_eq_adjugate g, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- **The coordinates of a conjugated element of `𝔰𝔩₂`, with the determinant
cleared.**  The three coordinates of `sl2CoordLinearEquiv` are the matrix
entries `(0,0)`, `(0,1)` and `(1,0)`. -/
theorem conj_coord_mul_det (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) (i : Fin 3) :
    sl2CoordLinearEquiv R (conjugate g X) i * Matrix.det (g : Matrix (Fin 2) (Fin 2) R)
      = ((g : Matrix (Fin 2) (Fin 2) R) * X.1 *
          Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) R)) (![0, 0, 1] i) (![0, 1, 0] i) := by
  fin_cases i <;> exact conj_entry_mul_det g X.1 _ _

/-- **The three basis matrices of `𝔰𝔩₂`** underlying `sl2Basis`: the diagonal
element `h`, the upper triangular `e` and the lower triangular `f`. -/
theorem sl2Basis_matrix_val (j : Fin 3) :
    ((sl2CoordLinearEquiv R).symm (Pi.single j (1 : R))).1 =
      (![!![1, 0; 0, -1], !![0, 1; 0, 0], !![0, 0; 1, 0]] :
        Fin 3 → Matrix (Fin 2) (Fin 2) R) j := by
  fin_cases j <;>
    · ext p q
      fin_cases p <;> fin_cases q <;> simp [sl2CoordLinearEquiv]

/-- **The nine entries of the adjoint representation of `GL₂` on `𝔰𝔩₂`,
multiplied by the determinant.**

Informal source: the adjoint action used in §2.2 and
`\begin{proposition}[Lie recovery]` (`prop:lie-recovery`) of
`Vasiu_integral_models_streamlined.tex`, and in the type-`A₁` central isogeny of
`prop:good-cover`.  With `a = g₀₀`, `b = g₀₁`, `c = g₁₀`, `d = g₁₁` the matrix of
`Ad(g)` in the basis `(h, e, f)` times `det g` is

```text
        ad + bc     -ac      bd
        -2ab        a²      -b²
         2cd        -c²      d²
```
-/
theorem representation_mul_det (g : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin 3) :
    (representation R g : Matrix (Fin 3) (Fin 3) R) i j *
        Matrix.det (g : Matrix (Fin 2) (Fin 2) R) =
      (Matrix.of ![
        ![(g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1 +
            (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 0,
          -((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 0),
          (g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 1],
        ![-(2 * ((g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 0 1)),
          (g : Matrix (Fin 2) (Fin 2) R) 0 0 * (g : Matrix (Fin 2) (Fin 2) R) 0 0,
          -((g : Matrix (Fin 2) (Fin 2) R) 0 1 * (g : Matrix (Fin 2) (Fin 2) R) 0 1)],
        ![2 * ((g : Matrix (Fin 2) (Fin 2) R) 1 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 1),
          -((g : Matrix (Fin 2) (Fin 2) R) 1 0 * (g : Matrix (Fin 2) (Fin 2) R) 1 0),
          (g : Matrix (Fin 2) (Fin 2) R) 1 1 * (g : Matrix (Fin 2) (Fin 2) R) 1 1]]) i j := by
  rw [representation_apply_eq_coord, conj_coord_mul_det, sl2Basis_matrix_val]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;> ring

end GL2Adjoint
end VasiuICM

import RequestProject.Vasiu.ModularCurveToricTarget

/-!
# The kernel of the standard `SL₂ → PGL₂` is `μ₂` on points

Informal source references.

* `Vasiu_integral_models_streamlined.tex`, §3 and §5: the standard type-`A₁`
  central isogeny `SL₂ → PGL₂` used to relate the derived group of the modular
  cover with the adjoint group.  In this repository the classical input is the
  premise
  `VasiuICM.ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny`
  (SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a)), and
  `ModularCurveToricTarget.centralIsogeny_of_kernel_finite` records exactly
  which of its clauses are still classical.

Centrality of the kernel is already proved in
`ModularCurveToricTarget.standardCoverDerivedToAdjoint_kernel_isCentral`.  This
module identifies that kernel explicitly with `μ₂` **on algebra-valued points**:
for every commutative `ℚ`-algebra `A`, a point of `SL₂` lies in the kernel
exactly when its matrix is the scalar matrix `a·1` for some `a` with `a² = 1`.

Main results.

* `determinantElement_eq_one_of_mem_specialLinear` — a point of the represented
  `SL₂` has determinant one;
* `representation_scalar_eq_one` — a scalar matrix acts trivially in the adjoint
  representation on `sl₂`;
* `kernel_points_scalar` — a kernel point is scalar with square-one scalar;
* `mem_kernel_of_scalar` — the converse;
* `mem_kernel_points_iff_mu2` — the resulting point-level identification of the
  kernel with `μ₂`.

What is deliberately *not* claimed.  This is the point-level (functor-of-points)
identification.  It does not prove that the coordinate algebra of the
scheme-theoretic kernel is the rank-two algebra `ℚ[a]/(a²-1)`, and therefore
does not by itself discharge the `Module.Finite ℚ` clause of
`AffineGroupHopf.Hom.IsCentralIsogeny`, nor the fppf surjectivity of
`O(PGL₂) → O(SL₂)`.  Those two remain the classical content of the retained
premise.
-/

noncomputable section
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM
namespace ModularCurveToricTarget

open scoped Matrix
open GL2Adjoint

variable (A : Type) [CommRing A] [Algebra ℚ A]

/-- The determinant of the matrix attached to a `GL₂`-point is the value of the
universal determinant element on that point. -/
theorem det_matrix_point (g : ModularCurveShimura.rationalGroup.Points A) :
    Matrix.det ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      AffineGroupHopf.Points.toAlgHom g ModularCurveDerived.determinantElement := by
  have := GeneralLinearCoordinate.det_matrixOfPoint (n := Fin 2) (k := ℚ)
    (A := A) (AffineGroupHopf.Points.toAlgHom g)
  convert this using 2 <;> first | rfl | (funext; rfl)

/-- **A point of the represented `SL₂` has determinant one.**

Informal source: the defining property of `SL₂` as the kernel of the
determinant character, used throughout §3 of
`Vasiu_integral_models_streamlined.tex`. -/
theorem determinantElement_eq_one_of_mem_specialLinear
    (g : ModularCurveShimura.rationalGroup.Points A)
    (hg : g ∈ ModularCurveDerived.specialLinear.points A) :
    AffineGroupHopf.Points.toAlgHom g ModularCurveDerived.determinantElement = 1 := by
  have h := (ModularCurveDerived.mem_specialLinear_points_iff g).mp hg
  have h1 := DFunLike.congr_fun h (LaurentPolynomial.T 1)
  rw [AffineGroupHopf.Hom.pointsMap_apply, AffineGroupHopf.Points.one_apply] at h1
  rw [AffineGroupHopf.Points.toAlgHom_apply]
  have hT : ModularCurveDerived.determinantAlgHom (LaurentPolynomial.T 1) =
      ModularCurveDerived.determinantElement := by
    rw [ModularCurveDerived.determinantAlgHom_T, zpow_one,
      ModularCurveDerived.determinantUnit_val]
  erw [LaurentPolynomial.counit_T, map_one] at h1
  erw [hT] at h1
  exact h1

/-- **A scalar matrix acts trivially in the adjoint representation on `sl₂`.**

Informal source: the standard fact that the centre of `GL₂` is the scalar torus
and acts trivially by conjugation, used in identifying the kernel of
`SL₂ → PGL₂` with `μ₂`. -/
theorem representation_scalar_eq_one {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (a : R)
    (ha : (g : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) a) :
    representation R g = 1 := by
  have hconj : conjugationMonoidHom R g = 1 := by
    apply LinearEquiv.ext
    intro X
    change conjugate g X = X
    apply Subtype.ext
    change (g : Matrix (Fin 2) (Fin 2) R) * X.1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R) = X.1
    have hcomm : (g : Matrix (Fin 2) (Fin 2) R) * X.1 =
        X.1 * (g : Matrix (Fin 2) (Fin 2) R) := by
      rw [ha]
      ext i j
      simp [Matrix.scalar_apply, Matrix.mul_apply, Matrix.diagonal, mul_comm]
    rw [hcomm, Matrix.mul_assoc]
    have hgg : (g : Matrix (Fin 2) (Fin 2) R) *
        ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
          Matrix (Fin 2) (Fin 2) R) = 1 := by
      simp
    rw [hgg, Matrix.mul_one]
  change (Matrix.GeneralLinearGroup.toLin' (sl2Basis R)).symm.toMonoidHom
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (sl2 R)).symm.toMonoidHom
      (conjugationMonoidHom R g)) = 1
  rw [hconj, map_one, map_one]

/-- **A point of the kernel of `SL₂ → PGL₂` is a scalar matrix with square-one
scalar.**

Informal source: the identification of the kernel of the standard type-`A₁`
central isogeny with `μ₂` (SGA 3, Exposé XXII, 4.2.10/4.2.11(a); §3 of
`Vasiu_integral_models_streamlined.tex`), here proved at the level of
algebra-valued points from the already proved facts that a matrix acting
trivially on `sl₂` is scalar and that `SL₂`-points have determinant one. -/
theorem kernel_points_scalar
    (h : ModularCurveDerived.specialLinear.toAffineGroup.Points A)
    (hh : h ∈ (AffineGroupHopf.Hom.kernel standardCoverDerivedToAdjoint).points A) :
    ∃ a : A, a ^ 2 = 1 ∧
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (AffineGroupHopf.Hom.pointsMap (A := A)
            ModularCurveDerived.specialLinear.inclusion h) :
          Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
        Matrix.scalar (Fin 2) a := by
  have hfact := AffineGroupHopf.ClosedSubgroup.inclusion_comp_factorMap
    (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup)
    (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
      ModularCurveDerived.specialLinear.inclusion)
    (by intro x hx; change x = 0 at hx; rw [hx, map_zero])
  have hker : AffineGroupHopf.Hom.pointsMap (A := A)
      standardCoverDerivedToAdjoint h = 1 :=
    (AffineGroupHopf.Hom.mem_kernel_points_iff standardCoverDerivedToAdjoint h).mp hh
  have hmem : AffineGroupHopf.Hom.pointsMap (A := A)
      ModularCurveDerived.specialLinear.inclusion h ∈
        (AffineGroupHopf.Hom.kernel GL2Adjoint.adjointQuotient).points A := by
    rw [AffineGroupHopf.Hom.mem_kernel_points_iff]
    have hcomp : AffineGroupHopf.Hom.pointsMap (A := A)
        (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
          ModularCurveDerived.specialLinear.inclusion) h = 1 := by
      rw [← hfact]
      change AffineGroupHopf.Hom.pointsMap (A := A)
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.ClosedSubgroup.whole
            ModularCurveShimura.adjointGroup).inclusion
          standardCoverDerivedToAdjoint) h = 1
      rw [AffineGroupHopf.Hom.pointsMap_comp]
      simp [hker]
    rw [AffineGroupHopf.Hom.pointsMap_comp] at hcomp
    exact hcomp
  set g := AffineGroupHopf.Hom.pointsMap (A := A)
    ModularCurveDerived.specialLinear.inclusion h with hg
  have hkQ : AffineGroupHopf.Hom.pointsMap (A := A) GL2Adjoint.adjointQuotient g = 1 :=
    (AffineGroupHopf.Hom.mem_kernel_points_iff GL2Adjoint.adjointQuotient g).mp hmem
  have hkAdj : AffineGroupHopf.Hom.pointsMap (G := GL2Adjoint.gl2) (H := GL2Adjoint.gl3)
      (A := A) (GL2Adjoint.adjointBialgHom :
        AffineGroupHopf.Hom GL2Adjoint.gl2 GL2Adjoint.gl3) g = 1 := by
    have hc : AffineGroupHopf.Hom.pointsMap (A := A) GL2Adjoint.adjointImageInclusion
        (AffineGroupHopf.Hom.pointsMap (A := A) GL2Adjoint.adjointQuotient g) = 1 := by
      rw [hkQ, map_one]
    rw [← GL2Adjoint.adjoint_factorization, AffineGroupHopf.Hom.pointsMap_comp]
    exact hc
  have hmatrix := congrArg
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ) hkAdj
  have hrep : GL2Adjoint.representation A
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) = 1 := by
    rw [GL2Adjoint.pointsMap_adjointBialgHom_matrix] at hmatrix
    simpa using! hmatrix
  obtain ⟨a, ha⟩ := GL2Adjoint.representation_eq_one_scalar
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) hrep
  refine ⟨a, ?_, ha⟩
  have hdet : Matrix.det
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) = 1 := by
    rw [det_matrix_point]
    exact determinantElement_eq_one_of_mem_specialLinear A g ⟨h, rfl⟩
  rw [ha] at hdet
  simpa [Matrix.det_fin_two, Matrix.scalar_apply, pow_two] using! hdet

/-- **Conversely, a scalar `SL₂`-point lies in the kernel of `SL₂ → PGL₂`.**

Informal source: as for `kernel_points_scalar`. -/
theorem mem_kernel_of_scalar
    (h : ModularCurveDerived.specialLinear.toAffineGroup.Points A) (a : A)
    (ha : ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
          (AffineGroupHopf.Hom.pointsMap (A := A)
            ModularCurveDerived.specialLinear.inclusion h) :
          Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
        Matrix.scalar (Fin 2) a) :
    h ∈ (AffineGroupHopf.Hom.kernel standardCoverDerivedToAdjoint).points A := by
  set g := AffineGroupHopf.Hom.pointsMap (A := A)
    ModularCurveDerived.specialLinear.inclusion h with hgdef
  have hrep : representation A
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g) = 1 :=
    representation_scalar_eq_one _ a ha
  have hadj : AffineGroupHopf.Hom.pointsMap (G := gl2) (H := gl3) (A := A)
      (adjointBialgHom : AffineGroupHopf.Hom gl2 gl3) g = 1 := by
    apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ).injective
    rw [pointsMap_adjointBialgHom_matrix, hrep, map_one]
  have hQ : AffineGroupHopf.Hom.pointsMap (A := A) adjointQuotient g = 1 := by
    apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
      (⟨adjointKernel⟩ : gl3.ClosedSubgroup) A
    change AffineGroupHopf.Hom.pointsMap (A := A) adjointImageInclusion
      (AffineGroupHopf.Hom.pointsMap (A := A) adjointQuotient g) = _
    rw [← AffineGroupHopf.Hom.pointsMap_comp, adjoint_factorization, hadj, map_one]
  rw [AffineGroupHopf.Hom.mem_kernel_points_iff]
  apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
    (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup) A
  have hfact := AffineGroupHopf.ClosedSubgroup.inclusion_comp_factorMap
    (AffineGroupHopf.ClosedSubgroup.whole ModularCurveShimura.adjointGroup)
    (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
      ModularCurveDerived.specialLinear.inclusion)
    (by intro x hx; change x = 0 at hx; rw [hx, map_zero])
  have hstep : AffineGroupHopf.Hom.pointsMap (A := A)
      (AffineGroupHopf.ClosedSubgroup.whole
        ModularCurveShimura.adjointGroup).inclusion
      (AffineGroupHopf.Hom.pointsMap (A := A) standardCoverDerivedToAdjoint h) =
      AffineGroupHopf.Hom.pointsMap (A := A)
        (AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
          ModularCurveDerived.specialLinear.inclusion) h := by
    rw [← AffineGroupHopf.Hom.pointsMap_comp]
    exact congrArg (fun f => AffineGroupHopf.Hom.pointsMap (A := A) f h) hfact
  rw [hstep, AffineGroupHopf.Hom.pointsMap_comp, map_one]
  exact hQ

/-- **The kernel of the standard `SL₂ → PGL₂` is `μ₂` on algebra-valued
points.**

Informal source: SGA 3, Exposé XXII, Proposition 4.2.10 and Remark 4.2.11(a),
specialized to the standard type-`A₁` isogeny; §3 of
`Vasiu_integral_models_streamlined.tex`.

For every commutative `ℚ`-algebra `A` a point of the represented `SL₂` lies in
the kernel exactly when its matrix is `a·1` with `a² = 1`.  This is the
functor-of-points identification of the kernel with `μ₂`; the scheme-theoretic
statement that the kernel's coordinate algebra is `ℚ[a]/(a²-1)`, and hence
finite over `ℚ`, is not asserted here. -/
theorem mem_kernel_points_iff_mu2
    (h : ModularCurveDerived.specialLinear.toAffineGroup.Points A) :
    h ∈ (AffineGroupHopf.Hom.kernel standardCoverDerivedToAdjoint).points A ↔
      ∃ a : A, a ^ 2 = 1 ∧
        ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
            (AffineGroupHopf.Hom.pointsMap (A := A)
              ModularCurveDerived.specialLinear.inclusion h) :
            Matrix.GeneralLinearGroup (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
          Matrix.scalar (Fin 2) a :=
  ⟨kernel_points_scalar A h, fun ⟨a, _, ha⟩ => mem_kernel_of_scalar A h a ha⟩

end ModularCurveToricTarget
end VasiuICM

#print axioms VasiuICM.ModularCurveToricTarget.kernel_points_scalar

#print axioms VasiuICM.ModularCurveToricTarget.mem_kernel_of_scalar

#print axioms VasiuICM.ModularCurveToricTarget.mem_kernel_points_iff_mu2

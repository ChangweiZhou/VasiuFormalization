import RequestProject.Vasiu.StandardModularFineLevelThreeFineModuli

/-!
# The functor-of-points universal property of the fine level-three scheme

Let `A` be a `ℚ`-algebra.  Write

* `MarkedLevelThree A` for the set of elliptic Weierstrass curves over `A` with an
  ordered full level-three basis, in the ring-theoretic sense of
  `RequestProject/Vasiu/LevelThreeNormalForm.lean`;
* `MarkedIso` for the relation of being related by a change of variables carrying
  the two marked points to the two marked points.

The main theorem of this module is a **natural bijection**

`moduliEquiv A : (MarkedLevelThree A) / MarkedIso  ≃  (CoordinateRing →ₐ[ℚ] A)`

between the moduli set of marked level-three families over `A` and the
`A`-points of the fixed fine level-three scheme, natural in `A`
(`classify_mapData`).  The bijection is given in one direction by the classifying
map constructed in
`RequestProject/Vasiu/StandardModularFineLevelThreeClassifyingMap.lean`, and in
the other by pulling back the fixed universal marked family
`universalMarked`.  `existsUnique_classify` records the same statement in
`∃!` form: the classifying map along which the universal family pulls back to a
given marked family exists and is unique.  Both the fixed scheme, the universal
family and the universal marked sections occur in the statement, and no
classifying datum is supplied by the caller.

Since `CoordinateRing` is the coordinate ring of the fixed affine scheme
`StandardModularFineLevelThreeScheme.scheme` over `ℚ`, `moduliEquiv` is a Yoneda
statement: the functor of points of that scheme on `ℚ`-algebras is the moduli
functor of elliptic curves with an ordered full level-three basis.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open LevelThreeNormalForm WeierstrassCurve

noncomputable section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

/-! ## Isomorphism of marked families -/

variable {A : Type*} [CommRing A]

/-- Two marked level-three families over `A` are isomorphic when a change of
variables carries one curve and its two marked points to the other. -/
def MarkedIso (M M' : MarkedLevelThree A) : Prop :=
  ∃ V : VariableChange A, V • M.W = M'.W ∧ vcX V M.x₁ = M'.x₁ ∧
    vcY V M.x₁ M.y₁ = M'.y₁ ∧ vcX V M.x₂ = M'.x₂ ∧ vcY V M.x₂ M.y₂ = M'.y₂

theorem MarkedIso.refl (M : MarkedLevelThree A) : MarkedIso M M :=
  ⟨1, one_smul _ _, vcX_one _, vcY_one _ _, vcX_one _, vcY_one _ _⟩

theorem MarkedIso.symm {M M' : MarkedLevelThree A} (h : MarkedIso M M') :
    MarkedIso M' M := by
  obtain ⟨V, hW, h1x, h1y, h2x, h2y⟩ := h
  refine ⟨V⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hW, inv_smul_smul]
  · rw [← h1x, ← vcX_mul, inv_mul_cancel, vcX_one]
  · rw [← h1x, ← h1y, ← vcY_mul, inv_mul_cancel, vcY_one]
  · rw [← h2x, ← vcX_mul, inv_mul_cancel, vcX_one]
  · rw [← h2x, ← h2y, ← vcY_mul, inv_mul_cancel, vcY_one]

theorem MarkedIso.trans {M M' M'' : MarkedLevelThree A}
    (h : MarkedIso M M') (h' : MarkedIso M' M'') : MarkedIso M M'' := by
  obtain ⟨V, hW, h1x, h1y, h2x, h2y⟩ := h
  obtain ⟨V', hW', h1x', h1y', h2x', h2y'⟩ := h'
  refine ⟨V' * V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul, hW, hW']
  · rw [vcX_mul, h1x, h1x']
  · rw [vcY_mul, h1x, h1y, h1y']
  · rw [vcX_mul, h2x, h2x']
  · rw [vcY_mul, h2x, h2y, h2y']

/-- The moduli equivalence relation on marked level-three families. -/
def markedSetoid (A : Type*) [CommRing A] : Setoid (MarkedLevelThree A) where
  r := MarkedIso
  iseqv := ⟨MarkedIso.refl, MarkedIso.symm, MarkedIso.trans⟩

/-! ## Isomorphic families have the same parameters -/

theorem paramC_eq_of_markedIso {M M' : MarkedLevelThree A} (h : MarkedIso M M') :
    M.paramC = M'.paramC ∧ M.paramB = M'.paramB := by
  obtain ⟨V, hW, h1x, h1y, h2x, h2y⟩ := h
  have key := M.normalize_unique (V := M'.normalize * V)
    (B := M'.paramB) (C := M'.paramC) ?_ ?_ ?_ ?_ ?_
  · exact ⟨key.2.1.symm, key.2.2.symm⟩
  · rw [vcX_mul, h1x, M'.normalize_first.1]
  · rw [vcY_mul, h1x, h1y, M'.normalize_first.2]
  · rw [vcX_mul, h2x, M'.normalize_second.1]
  · rw [vcY_mul, h2x, h2y, M'.normalize_second.2]
  · rw [mul_smul, hW, M'.normalize_smul]

/-! ## Inverting the constructed normalization -/

theorem vcX_normalize_inv_first (M : MarkedLevelThree A) :
    vcX M.normalize⁻¹ 0 = M.x₁ := by
  have h := vcX_mul M.normalize⁻¹ M.normalize M.x₁
  rw [inv_mul_cancel, vcX_one, M.normalize_first.1] at h
  exact h.symm

theorem vcY_normalize_inv_first (M : MarkedLevelThree A) :
    vcY M.normalize⁻¹ 0 0 = M.y₁ := by
  have h := vcY_mul M.normalize⁻¹ M.normalize M.x₁ M.y₁
  rw [inv_mul_cancel, vcY_one, M.normalize_first.1, M.normalize_first.2] at h
  exact h.symm

theorem vcX_normalize_inv_second (M : MarkedLevelThree A) :
    vcX M.normalize⁻¹ M.paramC = M.x₂ := by
  have h := vcX_mul M.normalize⁻¹ M.normalize M.x₂
  rw [inv_mul_cancel, vcX_one, M.normalize_second.1] at h
  exact h.symm

theorem vcY_normalize_inv_second (M : MarkedLevelThree A) :
    vcY M.normalize⁻¹ M.paramC (M.paramB + M.paramC) = M.y₂ := by
  have h := vcY_mul M.normalize⁻¹ M.normalize M.x₂ M.y₂
  rw [inv_mul_cancel, vcY_one, M.normalize_second.1, M.normalize_second.2] at h
  exact h.symm

/-! ## The bijection with the points of the fine level-three scheme -/

variable [Algebra ℚ A]

theorem classify_eq_of_markedIso {M M' : MarkedLevelThree A} (h : MarkedIso M M') :
    classify M = classify M' := by
  obtain ⟨hC, hB⟩ := paramC_eq_of_markedIso h
  refine coordinateRing_algHom_ext _ _ ?_ ?_
  · rw [classify_b, classify_b, hB]
  · rw [classify_c, classify_c, hC]

theorem markedIso_of_classify_eq {M M' : MarkedLevelThree A}
    (h : classify M = classify M') : MarkedIso M M' := by
  have hB : M.paramB = M'.paramB := by
    have := congrArg (fun f : CoordinateRing →ₐ[ℚ] A => f b) h
    simpa only [classify_b] using! this
  have hC : M.paramC = M'.paramC := by
    have := congrArg (fun f : CoordinateRing →ₐ[ℚ] A => f c) h
    simpa only [classify_c] using! this
  refine ⟨M'.normalize⁻¹ * M.normalize, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_smul, M.normalize_smul, hB, hC, ← M'.normalize_smul, inv_smul_smul]
  · rw [vcX_mul, M.normalize_first.1, vcX_normalize_inv_first]
  · rw [vcY_mul, M.normalize_first.1, M.normalize_first.2, vcY_normalize_inv_first]
  · rw [vcX_mul, M.normalize_second.1, hC, vcX_normalize_inv_second]
  · rw [vcY_mul, M.normalize_second.1, M.normalize_second.2, hB, hC,
      vcY_normalize_inv_second]

theorem markedIso_iff_classify_eq (M M' : MarkedLevelThree A) :
    MarkedIso M M' ↔ classify M = classify M' :=
  ⟨classify_eq_of_markedIso, markedIso_of_classify_eq⟩

/-- **First round trip.**  Pulling the universal marked family back along a point
of the fine level-three scheme and classifying the result returns that point. -/
theorem classify_universalMarked_mapData (psi : CoordinateRing →ₐ[ℚ] A) :
    classify (universalMarked.mapData (psi : CoordinateRing →+* A)) = psi := by
  refine coordinateRing_algHom_ext _ _ ?_ ?_
  · rw [classify_b, MarkedLevelThree.mapData_paramB, universalMarked_paramB]; rfl
  · rw [classify_c, MarkedLevelThree.mapData_paramC, universalMarked_paramC]; rfl

/-- **Second round trip.**  Every marked level-three family is isomorphic to the
pullback of the universal marked family along its own classifying map. -/
theorem markedIso_universalMarked_mapData (M : MarkedLevelThree A) :
    MarkedIso (universalMarked.mapData (classify M : CoordinateRing →+* A)) M := by
  refine markedIso_of_classify_eq ?_
  exact classify_universalMarked_mapData (classify M)

/-- **Uniqueness of the classifying map.**  If pulling the universal marked
family back along a `ℚ`-algebra map `psi` produces a family isomorphic to `M`,
then `psi` is the classifying map of `M`.  Nothing is supplied by the caller:
the hypothesis is only that some isomorphism of marked families exists. -/
theorem classify_unique {M : MarkedLevelThree A} (psi : CoordinateRing →ₐ[ℚ] A)
    (h : MarkedIso (universalMarked.mapData (psi : CoordinateRing →+* A)) M) :
    psi = classify M := by
  rw [← classify_universalMarked_mapData psi]
  exact classify_eq_of_markedIso h

/-- **Existence and uniqueness of the classifying map**, in one statement: every
marked level-three family over `A` is the pullback of the universal marked
family along exactly one `ℚ`-algebra map out of the fine level-three coordinate
ring. -/
theorem existsUnique_classify (M : MarkedLevelThree A) :
    ∃! psi : CoordinateRing →ₐ[ℚ] A,
      MarkedIso (universalMarked.mapData (psi : CoordinateRing →+* A)) M :=
  ⟨classify M, markedIso_universalMarked_mapData M, fun psi h => classify_unique psi h⟩

/-- **The functor-of-points universal property of the fixed fine level-three
scheme.**  The moduli set of elliptic curves over `A` with an ordered full
level-three basis, taken up to isomorphism, is in bijection with the
`ℚ`-algebra maps out of the fine level-three coordinate ring, i.e. with the
`A`-points of the fixed scheme.  The bijection sends a family to its classifying
map, and a point to the pullback of the fixed universal marked family. -/
def moduliEquiv (A : Type*) [CommRing A] [Algebra ℚ A] :
    Quotient (markedSetoid A) ≃ (CoordinateRing →ₐ[ℚ] A) where
  toFun := Quotient.lift classify fun _ _ h => classify_eq_of_markedIso h
  invFun psi := Quotient.mk (markedSetoid A)
    (universalMarked.mapData (psi : CoordinateRing →+* A))
  left_inv := by
    refine Quotient.ind fun M => ?_
    exact Quotient.sound (markedIso_universalMarked_mapData M)
  right_inv psi := classify_universalMarked_mapData psi

@[simp] theorem moduliEquiv_apply (M : MarkedLevelThree A) :
    moduliEquiv A (Quotient.mk (markedSetoid A) M) = classify M := rfl

@[simp] theorem moduliEquiv_symm_apply (psi : CoordinateRing →ₐ[ℚ] A) :
    (moduliEquiv A).symm psi
      = Quotient.mk (markedSetoid A)
          (universalMarked.mapData (psi : CoordinateRing →+* A)) := rfl

/-! ## Naturality in the base -/

/-- **Naturality of the classifying map under arbitrary base change.** -/
theorem classify_mapData {A' : Type*} [CommRing A'] [Algebra ℚ A']
    (M : MarkedLevelThree A) (φ : A →ₐ[ℚ] A') :
    classify (M.mapData (φ : A →+* A')) = φ.comp (classify M) := by
  refine coordinateRing_algHom_ext _ _ ?_ ?_
  · rw [classify_b, MarkedLevelThree.mapData_paramB]
    show φ M.paramB = φ (classify M b)
    rw [classify_b]
  · rw [classify_c, MarkedLevelThree.mapData_paramC]
    show φ M.paramC = φ (classify M c)
    rw [classify_c]

/-- **Naturality of the moduli bijection.**  The moduli bijection commutes with
arbitrary base change of the marked family. -/
theorem moduliEquiv_natural {A' : Type*} [CommRing A'] [Algebra ℚ A']
    (M : MarkedLevelThree A) (φ : A →ₐ[ℚ] A') :
    moduliEquiv A' (Quotient.mk (markedSetoid A') (M.mapData (φ : A →+* A')))
      = φ.comp (moduliEquiv A (Quotient.mk (markedSetoid A) M)) :=
  classify_mapData M φ

end

end StandardModularFineLevelThreeScheme
end VasiuICM

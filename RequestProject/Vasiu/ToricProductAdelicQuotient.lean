import RequestProject.Vasiu.ToricProductPointCoordinates

/-! The exact toric production double quotient projects bijectively to the
cover quotient. The inverse inserts the identity torus coordinate; its inverse
law uses the proved rational-times-level factorization, with that exact sign. -/
noncomputable section
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
namespace VasiuICM.ToricProductPointCoordinates
open ModularCurveShimura StandardModularHodgePeriod

abbrev TargetPairs := hodgeDomain.carrier × ModularCurveToricTarget.group.Points RationalFiniteAdeleRing

def projectPair (a : TargetPairs) : ComplexUniformizationPairs :=
  (a.1, (pointsEquiv RationalFiniteAdeleRing a.2).1)

def includePair (a : ComplexUniformizationPairs) : TargetPairs :=
  (a.1, (pointsEquiv RationalFiniteAdeleRing).symm (a.2, 1))

@[simp] theorem projectPair_includePair (a : ComplexUniformizationPairs) :
    projectPair (includePair a) = a := by
  simp only [projectPair, includePair, MulEquiv.apply_symm_apply]

variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
local notation "idx" => ModularPrincipalLevelIndex.three p hp hp5
local notation "HT" => toricTargetPrimeToPFiniteAdelicLevel p hp idx
local notation "HC" => standardModularCoverPrimeToPFiniteAdelicLevel p hp idx

theorem projectPair_respects {a b : TargetPairs}
    (h : adelicEquivalent ModularCurveToricTarget.group hodgeDomain HT a b) :
    adelicEquivalent rationalGroup modularRationalHodgeDomain HC (projectPair a) (projectPair b) := by
  obtain ⟨q, k, hJ, ha⟩ := h
  refine ⟨(pointsEquiv ℚ q).1,
    ⟨(pointsEquiv RationalFiniteAdeleRing k.val).1,
      ((mem_productionLevel_iff p hp idx k.val).mp k.property).1⟩, ?_, ?_⟩
  · exact hJ
  · have hh := congrArg (fun x => (pointsEquiv RationalFiniteAdeleRing x).1) ha
    simpa only [projectPair, map_mul, pointsEquiv_scalar, Prod.fst_mul] using! hh

theorem includePair_respects {a b : ComplexUniformizationPairs}
    (h : adelicEquivalent rationalGroup modularRationalHodgeDomain HC a b) :
    adelicEquivalent ModularCurveToricTarget.group hodgeDomain HT (includePair a) (includePair b) := by
  obtain ⟨q, k, hJ, ha⟩ := h
  let qt := (pointsEquiv ℚ).symm (q, 1)
  let kt := (pointsEquiv RationalFiniteAdeleRing).symm (k.val, 1)
  have hkt : kt ∈ (HT).subgroup := by
    apply (mem_productionLevel_iff p hp idx kt).mpr
    simpa only [kt, MulEquiv.apply_symm_apply] using!
      And.intro k.property (multiplicativePrimeToPAssembledPrincipalSubgroup p hp 3).one_mem
  refine ⟨qt, ⟨kt, hkt⟩, ?_, ?_⟩
  · change b.1 = rationalConjugateHodgePoint (pointsEquiv ℚ qt).1 a.1
    change b.1 = rationalConjugateHodgePoint q a.1 at hJ
    simpa only [qt, MulEquiv.apply_symm_apply] using! hJ
  · apply (pointsEquiv RationalFiniteAdeleRing).injective
    simp only [includePair, qt, kt, map_mul, pointsEquiv_scalar,
      MulEquiv.apply_symm_apply, Prod.mk_mul_mk, map_one, mul_one, one_mul]
    exact Prod.ext ha rfl

/-- The omitted torus coordinate is restored by an actual rational point and
an actual member of the exact level, not by a supplied quotient bijection. -/
theorem include_project_rel (a : TargetPairs) :
    adelicEquivalent ModularCurveToricTarget.group hodgeDomain HT
      (includePair (projectPair a)) a := by
  obtain ⟨q, h, hh, he⟩ := StandardModularToricClassSet.toric_double_coset_singleton
    (p := p) hp hp5 (pointsEquiv RationalFiniteAdeleRing a.2).2
  let qt := (pointsEquiv ℚ).symm (1, q)
  let kt := (pointsEquiv RationalFiniteAdeleRing).symm (1, h)
  have hkt : kt ∈ (HT).subgroup := by
    apply (mem_productionLevel_iff p hp idx kt).mpr
    simpa only [kt, MulEquiv.apply_symm_apply] using! And.intro (HC).subgroup.one_mem hh
  refine ⟨qt, ⟨kt, hkt⟩, ?_, ?_⟩
  · change a.1 = rationalConjugateHodgePoint (pointsEquiv ℚ qt).1 a.1
    apply Subtype.ext
    change a.1.val = rationalToRealGL2 (pointsEquiv ℚ qt).1 * a.1.val *
      (rationalToRealGL2 (pointsEquiv ℚ qt).1)⁻¹
    simp only [qt, MulEquiv.apply_symm_apply, map_one, inv_one, one_mul, mul_one]
  · apply (pointsEquiv RationalFiniteAdeleRing).injective
    simp only [includePair, projectPair, qt, kt, map_mul, pointsEquiv_scalar,
      MulEquiv.apply_symm_apply, Prod.mk_mul_mk, map_one, one_mul, mul_one]
    exact Prod.ext rfl he

/-- Projection onto the genuine cover quotient at the exact production level. -/
def quotientProjectionEquiv :
    AdelicDoubleQuotient ModularCurveToricTarget.group hodgeDomain HT ≃
      AdelicDoubleQuotient rationalGroup modularRationalHodgeDomain HC where
  toFun x := Quotient.map projectPair (fun _ _ h => projectPair_respects p hp hp5 h) x
  invFun x := Quotient.map includePair (fun _ _ h => includePair_respects p hp hp5 h) x
  left_inv x := Quotient.inductionOn x (fun a => Quotient.sound (include_project_rel p hp hp5 a))
  right_inv x := Quotient.inductionOn x (fun a => by
    change Quotient.mk _ (projectPair (includePair a)) = Quotient.mk _ a
    rw [projectPair_includePair])

@[simp] theorem quotientProjectionEquiv_mk (a : TargetPairs) :
    quotientProjectionEquiv p hp hp5 (Quotient.mk _ a) = Quotient.mk _ (projectPair a) := rfl

#print axioms projectPair_respects
#print axioms includePair_respects
#print axioms include_project_rel
#print axioms quotientProjectionEquiv
end VasiuICM.ToricProductPointCoordinates

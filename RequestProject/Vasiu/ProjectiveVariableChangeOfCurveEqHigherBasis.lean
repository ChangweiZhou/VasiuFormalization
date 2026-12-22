import RequestProject.Vasiu.ProjectiveVariableChangeOfCurveEq
import RequestProject.Vasiu.WeierstrassCubicVariableChangeDrinfeldPoints

/-! Exact higher-level basis transport across the native variable-change iso
with an identified changed equation. Lower first-generator alignment is read
back through that same iso; normalized higher-level data are produced. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
variable {A : Type u} [CommRing A]
variable (W : WeierstrassCurve A) [W.IsElliptic]
  (v : WeierstrassCurve.VariableChange A) (W' : WeierstrassCurve A) [W'.IsElliptic]
  (h : v • W = W')
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of A))

def curveEqSectionEquiv :
    SchemeHomOver t (projectiveCommGroupScheme W').hom ≃
      SchemeHomOver t (projectiveCommGroupScheme W).hom := by
  subst W'
  exact variableChangeSectionEquiv W v t

 theorem curveEqSectionEquiv_apply_val
    (P : SchemeHomOver t (projectiveCommGroupScheme W').hom) :
    (curveEqSectionEquiv W v W' h t P).val =
      P.val ≫ (projectiveVariableChangeIsoOfCurveEq W v W' h).hom := by
  subst W'
  simp [curveEqSectionEquiv, projectiveVariableChangeIsoOfCurveEq,
    variableChangeSectionEquiv, variableChangeSection]
  rfl

 theorem curveEqSectionEquiv_nsmul (n : ℕ)
    (P : SchemeHomOver t (projectiveCommGroupScheme W').hom) :
    curveEqSectionEquiv W v W' h t
        ((projectiveCommGroupScheme W').toAnthropicRelativeGroupLaw.nsmul t n P) =
      (projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul t n
        (curveEqSectionEquiv W v W' h t P) := by
  subst W'
  exact variableChangeSection_nsmul W v t n P

 theorem curveEqSectionEquiv_symm_basis (n : ℕ)
    (P Q : SchemeHomOver t (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n t P Q) :
    (projectiveCommGroupScheme W').IsDrinfeldBasisOver n t
      ((curveEqSectionEquiv W v W' h t).symm P)
      ((curveEqSectionEquiv W v W' h t).symm Q) := by
  subst W'
  apply (isDrinfeldBasisOver_projectiveVariableChange_iff W v t n _ _).mpr
  simpa only [curveEqSectionEquiv, ← variableChangeSectionEquiv_apply,
    Equiv.apply_symm_apply] using hb

 theorem curveEqSectionEquiv_symm_lower_first (n : ℕ)
    (P : SchemeHomOver t (projectiveCommGroupScheme W).hom)
    (P0 : SchemeHomOver t (projectiveCommGroupScheme W').hom)
    (hp : ((projectiveCommGroupScheme W).toAnthropicRelativeGroupLaw.nsmul t n P).val =
      P0.val ≫ (projectiveVariableChangeIsoOfCurveEq W v W' h).hom) :
    (projectiveCommGroupScheme W').toAnthropicRelativeGroupLaw.nsmul t n
      ((curveEqSectionEquiv W v W' h t).symm P) = P0 := by
  apply (curveEqSectionEquiv W v W' h t).injective
  rw [curveEqSectionEquiv_nsmul, Equiv.apply_symm_apply]
  apply Subtype.ext
  rw [curveEqSectionEquiv_apply_val]
  exact hp

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.curveEqSectionEquiv_symm_basis
#print axioms VasiuICM.WeierstrassCubic.curveEqSectionEquiv_symm_lower_first

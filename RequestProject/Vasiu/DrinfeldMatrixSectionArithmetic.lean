import RequestProject.Vasiu.DrinfeldMatrixPairIndex
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! Literal column combinations of the original scheme sections. The matrix
acts on BOTH coefficient indices by the explicitly checked pair action. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n]

def matrixFirstSection (P Q : SchemeHomOver t G.hom)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) : SchemeHomOver t G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver t P Q (A 0 0).val (A 1 0).val

def matrixSecondSection (P Q : SchemeHomOver t G.hom)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) : SchemeHomOver t G.hom :=
  G.toAnthropicRelativeGroupLaw.linCombOver t P Q (A 0 1).val (A 1 1).val

theorem linComb_matrix_mod (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P)^n=1)
    (hQ : (schemeHomOverToOverHom Q)^n=1)
    (A : Matrix (Fin 2) (Fin 2) (ZMod n)) (z : ZMod n × ZMod n) :
    G.toAnthropicRelativeGroupLaw.linCombOver t
      (G.matrixFirstSection t P Q A) (G.matrixSecondSection t P Q A) z.1.val z.2.val =
    G.toAnthropicRelativeGroupLaw.linCombOver t P Q
      (DrinfeldMatrixIndex.pairMap A z).1.val (DrinfeldMatrixIndex.pairMap A z).2.val := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  rw [G.toAnthropicRelativeGroupLaw_linComb]
  have h := DrinfeldMatrixIndex.indexHom_pairMap
    (G.drinfeldIndexHom t P Q hP hQ) A z
  simpa only [G.drinfeldIndexHom_apply,matrixFirstSection,matrixSecondSection] using! h.symm

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.linComb_matrix_mod

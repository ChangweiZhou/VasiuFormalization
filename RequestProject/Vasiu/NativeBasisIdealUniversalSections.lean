import RequestProject.Vasiu.NativeTorsionPairBasisFiniteEtale
import RequestProject.Vasiu.NativeBasisTorsionPairMap

/-! Literal universal sections and finite étale structure of the native
basis cut for an arbitrary smooth relative curve group over an affine base. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (n : ℕ) [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]

def basisIdealBase : (G.torsionPairBasisIdeal n).subscheme ⟶ Spec (CommRingCat.of R) :=
  (G.torsionPairBasisIdeal n).subschemeι ≫ G.torsionPairBase n

def basisIdealFirst : SchemeHomOver (G.basisIdealBase n) G.hom :=
  schemeHomOverComp (G.torsionPairBasisIdeal n).subschemeι rfl (G.torsionPairFirst n)

def basisIdealSecond : SchemeHomOver (G.basisIdealBase n) G.hom :=
  schemeHomOverComp (G.torsionPairBasisIdeal n).subschemeι rfl (G.torsionPairSecond n)

theorem basisIdeal_basis : G.IsDrinfeldBasisOver n (G.basisIdealBase n)
    (G.basisIdealFirst n) (G.basisIdealSecond n) := by
  apply (G.torsionPairBasisIdeal_comap_iff n (G.torsionPairBasisIdeal n).subschemeι).mp
  simpa only [Category.id_comp] using!
    AnthropicBasisRepresentationAux.comap_comp_subschemeι_eq_bot
      (G.torsionPairBasisIdeal n) (𝟙 _)

theorem basisIdeal_finiteEtale : IsFinite (G.basisIdealBase n) ∧ Etale (G.basisIdealBase n) :=
  G.torsionPairBasisIdeal_finiteEtale n

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisIdeal_basis
#print axioms VasiuICM.CommGroupSchemeOver.basisIdeal_finiteEtale

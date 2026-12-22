import RequestProject.Reuse.AnthropicDrinfeldBasisRepresentation

/-! Identify an actual closed cut with an open subscheme when the two literal
inclusions factor through each other. The maps are constructed, and inversion
uses monomorphy of the original inclusions. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.Opens)
  (hJU : Set.range J.subschemeι ⊆ Set.range U.ι)
  (hUJ : J.comap U.ι = ⊥)

def idealSheafOpenCutIso : J.subscheme ≅ U.toScheme := by
  let f := IsOpenImmersion.lift U.ι J.subschemeι hJU
  let g := Classical.choose
    (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J U.ι hUJ)
  have hg : g ≫ J.subschemeι=U.ι := Classical.choose_spec
    (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot J U.ι hUJ)
  have hf : f ≫ U.ι=J.subschemeι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨f,g,?_,?_⟩
  · apply (cancel_mono J.subschemeι).mp
    rw [Category.assoc,hg,hf,Category.id_comp]
  · apply (cancel_mono U.ι).mp
    rw [Category.assoc,hf,hg,Category.id_comp]

@[reassoc] theorem idealSheafOpenCutIso_hom_inclusion :
    (idealSheafOpenCutIso J U hJU hUJ).hom ≫ U.ι = J.subschemeι := by
  dsimp only [idealSheafOpenCutIso]
  exact IsOpenImmersion.lift_fac _ _ _

include U hJU hUJ in
theorem idealSheafOpenCut_isOpenImmersion : IsOpenImmersion J.subschemeι := by
  rw [← idealSheafOpenCutIso_hom_inclusion J U hJU hUJ]
  infer_instance

end VasiuICM
#print axioms VasiuICM.idealSheafOpenCutIso
#print axioms VasiuICM.idealSheafOpenCutIso_hom_inclusion
#print axioms VasiuICM.idealSheafOpenCut_isOpenImmersion

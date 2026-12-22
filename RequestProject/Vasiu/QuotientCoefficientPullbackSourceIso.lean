import RequestProject.Vasiu.KernelGraphBaseChangeCongruence
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! The source of a base-changed quotient is the original coefficient-changed
source. This is obtained from the proved source cartesian square and native
pullback pasting, with exact projections and action equivariance. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y S T X' : Scheme} (q : X ⟶ Y) (r : Y ⟶ S) (p : X ⟶ S)
variable (h : q ≫ r = p) (t : T ⟶ S)
variable (c : X' ⟶ X) (p' : X' ⟶ T) (hc : IsPullback c p' p t)

def quotientCoefficientSourceIso : X' ≅ pullback q (pullback.fst r t) :=
  hc.isoPullback ≪≫ pullback.congrHom h.symm rfl ≪≫
    (pullbackRightPullbackFstIso r t q).symm

@[reassoc] theorem quotientCoefficientSourceIso_fst :
    (quotientCoefficientSourceIso q r p h t c p' hc).hom ≫
      pullback.fst q (pullback.fst r t) = c := by
  simp only [quotientCoefficientSourceIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    pullbackRightPullbackFstIso_inv_fst,pullback.congrHom_hom,pullback.map,
    pullback.lift_fst,Category.comp_id,hc.isoPullback_hom_fst]

@[reassoc] theorem quotientCoefficientSourceIso_snd_snd :
    (quotientCoefficientSourceIso q r p h t c p' hc).hom ≫
      pullback.snd q (pullback.fst r t) ≫ pullback.snd r t = p' := by
  simp only [quotientCoefficientSourceIso,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    pullbackRightPullbackFstIso_inv_snd_snd,pullback.congrHom_hom,pullback.map,
    pullback.lift_snd,Category.comp_id,hc.isoPullback_hom_snd]

@[reassoc] theorem quotientCoefficientSourceIso_snd_fst :
    (quotientCoefficientSourceIso q r p h t c p' hc).hom ≫
      pullback.snd q (pullback.fst r t) ≫ pullback.fst r t = c ≫ q := by
  rw [← pullback.condition,quotientCoefficientSourceIso_fst_assoc]

theorem quotientCoefficientSourceIso_equivariant
    {I : Type} (a : I → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
    (a' : I → (X' ⟶ X'))
    (hap : ∀ i, a' i ≫ p' = p') (hac : ∀ i, a' i ≫ c = c ≫ a i) (i : I) :
    a' i ≫ (quotientCoefficientSourceIso q r p h t c p' hc).hom =
      (quotientCoefficientSourceIso q r p h t c p' hc).hom ≫
        kernelGraphBaseChangeAction q (pullback.fst r t) a ha i := by
  apply pullback.hom_ext
  · simp only [Category.assoc,quotientCoefficientSourceIso_fst,
      kernelGraphBaseChangeAction_fst,quotientCoefficientSourceIso_fst_assoc,hac]
  · apply pullback.hom_ext
    · simp only [Category.assoc,kernelGraphBaseChangeAction_snd_assoc,
        quotientCoefficientSourceIso_snd_fst]
      rw [← Category.assoc,hac,Category.assoc,ha]
    · simp only [Category.assoc,kernelGraphBaseChangeAction_snd_assoc,
        quotientCoefficientSourceIso_snd_snd,hap]

#print axioms quotientCoefficientSourceIso
#print axioms quotientCoefficientSourceIso_equivariant
end VasiuICM

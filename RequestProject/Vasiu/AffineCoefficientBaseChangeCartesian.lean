import RequestProject.Vasiu.AffineCoefficientIteratedBaseChange
import RequestProject.Vasiu.OverMorphismBaseChange

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)
  (E : Type u) [CommRing E] [Algebra D E]

@[reassoc (attr := simp)]
theorem affineCoefficientBaseChangeMap_fst :
    affineCoefficientBaseChangeMap p q f hf E ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ f := by simp [affineCoefficientBaseChangeMap,pullback.map]

@[reassoc (attr := simp)]
theorem affineCoefficientBaseChangeMap_snd :
    affineCoefficientBaseChangeMap p q f hf E ≫ pullback.snd _ _ = pullback.snd _ _ :=
  affineCoefficientBaseChangeMap_structure p q f hf E

theorem affineCoefficientBaseChangeMap_isPullback :
    IsPullback (affineCoefficientBaseChangeMap p q f hf E)
      (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D E))))
      (pullback.fst q (Spec.map (CommRingCat.ofHom (algebraMap D E)))) f := by
  simpa only [affineCoefficientBaseChangeMap,pullback.map,Category.comp_id,
    overMorphismBaseChange] using overMorphismBaseChange_isPullback p q f hf
      (Spec.map (CommRingCat.ofHom (algebraMap D E)))

end VasiuICM
#print axioms VasiuICM.affineCoefficientBaseChangeMap_fst
#print axioms VasiuICM.affineCoefficientBaseChangeMap_isPullback

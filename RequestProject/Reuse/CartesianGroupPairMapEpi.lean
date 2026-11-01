import RequestProject.Reuse.GenericBaseChangeWordEpi

/-! Epimorphy of the exact pair map from an actual flat-surjective cartesian
comparison. No new cover or group-compatibility premise is introduced. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

 theorem cartesianPairMap_epi
    {X Y S T : Scheme.{u}} (q : X ⟶ Y) (a : X ⟶ S) (p : Y ⟶ T) (b : S ⟶ T)
    (H : IsPullback q a p b) [Flat b] [Surjective b] :
    Epi (pullback.map a a p p q q b H.w.symm H.w.symm) := by
  let e : pullback p b ≅ X := H.isoPullback.symm
  have he : e.inv ≫ pullback.snd p b = a := H.isoPullback_hom_snd
  have hp := baseChangeWordPair_epi p b a e he
  simpa only [baseChangeWordPair, baseChangeWordMap, e, Iso.symm_inv,
    H.isoPullback_hom_fst] using hp

end VasiuICM
#print axioms VasiuICM.cartesianPairMap_epi

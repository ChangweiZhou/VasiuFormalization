import RequestProject.Vasiu.LocalizedTailMapTransport
import RequestProject.Vasiu.ActualLocalizedRefinedGeometry
import RequestProject.Reuse.GenericBaseChangeWordEpi
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
 theorem localizedTailPullbackMap_epi {C E K X : Scheme}
 (p : X ⟶ C) (b : E ⟶ C) (v : K ⟶ E) (w : K ⟶ C)
 (h : v ≫ b = w) [Flat v] [Surjective v] :
 Epi (localizedTailPullbackMap w b v h p) := by
   let e := localizedRefinedModelFullIso p b v w h
   have he : e.inv ≫ pullback.snd (pullback.snd p b) v = pullback.snd p w := by
    rw [← localizedRefinedModelFullIso_hom_snd p b v w h]
    simp only [e,Iso.inv_hom_id_assoc]
   have hh := baseChangeWordMap_epi (pullback.snd p b) v e
   simpa only [baseChangeWordMap,e,localizedRefinedModelFullIso_inv_fst,
     localizedTailPullbackMap] using hh
end VasiuICM
#print axioms VasiuICM.localizedTailPullbackMap_epi

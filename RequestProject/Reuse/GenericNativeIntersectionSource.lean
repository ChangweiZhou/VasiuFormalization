import RequestProject.Reuse.GenericNativeIntersection

/- Generic categorical certificate: intersection comparison from a Cartesian source. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
  {G V F Pa Pb Z T : 𝒞}
  (p : G ⟶ V) (beta : F ⟶ V) (ia : Pa ⟶ G) (ib : Pb ⟶ G)
  (f : Z ⟶ Pa) (g : Z ⟶ Pb) (H : IsPullback f g ia ib)
  (r : T ⟶ Z) (t : T ⟶ F) (HS : IsPullback r t (f ≫ ia ≫ p) beta)

def sourceNativeIntersectionIso : T ≅
    pullback (pullback.fst (pullback.fst p beta) ia)
      (pullback.fst (pullback.fst p beta) ib) :=
  HS.isoPullback ≪≫ nativeIntersectionIso p beta ia ib f g H

@[reassoc] theorem sourceNativeIntersectionIso_left_patch :
    (sourceNativeIntersectionIso p beta ia ib f g H r t HS).hom ≫
      pullback.fst _ _ ≫ pullback.snd (pullback.fst p beta) ia = r ≫ f := by
  simp only [sourceNativeIntersectionIso, Iso.trans_hom, Category.assoc,
    nativeIntersectionIso_fst_assoc, nativeIntersectionLeft_snd,
    IsPullback.isoPullback_hom_fst_assoc]

@[reassoc] theorem sourceNativeIntersectionIso_right_patch :
    (sourceNativeIntersectionIso p beta ia ib f g H r t HS).hom ≫
      pullback.snd _ _ ≫ pullback.snd (pullback.fst p beta) ib = r ≫ g := by
  simp only [sourceNativeIntersectionIso, Iso.trans_hom, Category.assoc,
    nativeIntersectionIso_snd_assoc, nativeIntersectionRight_snd,
    IsPullback.isoPullback_hom_fst_assoc]

@[reassoc] theorem sourceNativeIntersectionIso_left_ground :
    (sourceNativeIntersectionIso p beta ia ib f g H r t HS).hom ≫
      pullback.fst _ _ ≫ pullback.fst (pullback.fst p beta) ia ≫
        pullback.snd p beta = t := by
  simp only [sourceNativeIntersectionIso, Iso.trans_hom, Category.assoc,
    nativeIntersectionIso_fst_assoc, nativeIntersectionLeft_fst_assoc,
    nativeIntersectionTotal_snd, IsPullback.isoPullback_hom_snd]

@[reassoc] theorem sourceNativeIntersectionIso_right_ground :
    (sourceNativeIntersectionIso p beta ia ib f g H r t HS).hom ≫
      pullback.snd _ _ ≫ pullback.fst (pullback.fst p beta) ib ≫
        pullback.snd p beta = t := by
  simp only [sourceNativeIntersectionIso, Iso.trans_hom, Category.assoc,
    nativeIntersectionIso_snd_assoc, nativeIntersectionRight_fst_assoc,
    nativeIntersectionTotal_snd, IsPullback.isoPullback_hom_snd]

end VasiuICM
#print axioms VasiuICM.sourceNativeIntersectionIso
#print axioms VasiuICM.sourceNativeIntersectionIso_left_patch
#print axioms VasiuICM.sourceNativeIntersectionIso_right_patch
#print axioms VasiuICM.sourceNativeIntersectionIso_left_ground
#print axioms VasiuICM.sourceNativeIntersectionIso_right_ground

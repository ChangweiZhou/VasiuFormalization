import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/- Literal native intersections after base change, via categorical pasting. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
  {G V F Pa Pb Z : 𝒞}
  (p : G ⟶ V) (beta : F ⟶ V) (ia : Pa ⟶ G) (ib : Pb ⟶ G)
  (f : Z ⟶ Pa) (g : Z ⟶ Pb) (H : IsPullback f g ia ib)

/-- The common map from the base-changed overlap to the base-changed whole space. -/
def nativeIntersectionTotal : pullback (f ≫ ia ≫ p) beta ⟶ pullback p beta :=
  pullback.lift (pullback.fst _ _ ≫ f ≫ ia) (pullback.snd _ _)
    (by simpa only [Category.assoc] using! (pullback.condition (f := f ≫ ia ≫ p) (g := beta)))

@[reassoc] theorem nativeIntersectionTotal_fst :
    nativeIntersectionTotal p beta ia f ≫ pullback.fst p beta =
      pullback.fst (f ≫ ia ≫ p) beta ≫ f ≫ ia := by
  exact pullback.lift_fst _ _ _

@[reassoc] theorem nativeIntersectionTotal_snd :
    nativeIntersectionTotal p beta ia f ≫ pullback.snd p beta =
      pullback.snd (f ≫ ia ≫ p) beta := by
  exact pullback.lift_snd _ _ _

def nativeIntersectionLeft : pullback (f ≫ ia ≫ p) beta ⟶
    pullback (pullback.fst p beta) ia :=
  pullback.lift (nativeIntersectionTotal p beta ia f) (pullback.fst _ _ ≫ f)
    (by simpa only [Category.assoc] using! nativeIntersectionTotal_fst p beta ia f)

def nativeIntersectionRight : pullback (f ≫ ia ≫ p) beta ⟶
    pullback (pullback.fst p beta) ib :=
  pullback.lift (nativeIntersectionTotal p beta ia f) (pullback.fst _ _ ≫ g)
    (by
      rw [nativeIntersectionTotal_fst, Category.assoc, H.w])

@[reassoc] theorem nativeIntersectionLeft_fst :
    nativeIntersectionLeft p beta ia f ≫ pullback.fst (pullback.fst p beta) ia =
      nativeIntersectionTotal p beta ia f := by exact pullback.lift_fst _ _ _
@[reassoc] theorem nativeIntersectionLeft_snd :
    nativeIntersectionLeft p beta ia f ≫ pullback.snd (pullback.fst p beta) ia =
      pullback.fst (f ≫ ia ≫ p) beta ≫ f := by exact pullback.lift_snd _ _ _
@[reassoc] theorem nativeIntersectionRight_fst :
    nativeIntersectionRight p beta ia ib f g H ≫ pullback.fst (pullback.fst p beta) ib =
      nativeIntersectionTotal p beta ia f := by exact pullback.lift_fst _ _ _
@[reassoc] theorem nativeIntersectionRight_snd :
    nativeIntersectionRight p beta ia ib f g H ≫ pullback.snd (pullback.fst p beta) ib =
      pullback.fst (f ≫ ia ≫ p) beta ≫ g := by exact pullback.lift_snd _ _ _

private theorem nativeIntersection_leftCartesian :
    IsPullback (pullback.fst (f ≫ ia ≫ p) beta)
      (nativeIntersectionLeft p beta ia f) f
      (pullback.snd (pullback.fst p beta) ia) := by
  have hbottom := (IsPullback.of_hasPullback (pullback.fst p beta) ia).flip.paste_vert
    (IsPullback.of_hasPullback p beta)
  have hout : IsPullback (pullback.fst (f ≫ ia ≫ p) beta)
      (nativeIntersectionLeft p beta ia f ≫
        (pullback.fst (pullback.fst p beta) ia ≫ pullback.snd p beta))
      (f ≫ (ia ≫ p)) beta := by
    simpa only [← Category.assoc, nativeIntersectionLeft_fst,
      nativeIntersectionTotal_snd] using IsPullback.of_hasPullback (f ≫ ia ≫ p) beta
  exact hout.of_bot (nativeIntersectionLeft_snd p beta ia f).symm hbottom

/-- The overlap square is preserved on the literal pulled-back native cover. -/
theorem nativeIntersection_isPullback :
    IsPullback (nativeIntersectionLeft p beta ia f)
      (nativeIntersectionRight p beta ia ib f g H)
      (pullback.fst (pullback.fst p beta) ia)
      (pullback.fst (pullback.fst p beta) ib) := by
  have hout := (nativeIntersection_leftCartesian p beta ia f).paste_horiz H.flip
  have hout' : IsPullback
      (nativeIntersectionRight p beta ia ib f g H ≫
        pullback.snd (pullback.fst p beta) ib)
      (nativeIntersectionLeft p beta ia f) ib
      (pullback.fst (pullback.fst p beta) ia ≫ pullback.fst p beta) := by
    rw [nativeIntersectionRight_snd, pullback.condition]
    exact hout
  have hw : nativeIntersectionRight p beta ia ib f g H ≫
      pullback.fst (pullback.fst p beta) ib =
        nativeIntersectionLeft p beta ia f ≫ pullback.fst (pullback.fst p beta) ia := by
    rw [nativeIntersectionRight_fst, nativeIntersectionLeft_fst]
  exact (hout'.of_right hw
    (IsPullback.of_hasPullback (pullback.fst p beta) ib).flip).flip

def nativeIntersectionIso : pullback (f ≫ ia ≫ p) beta ≅
    pullback (pullback.fst (pullback.fst p beta) ia)
      (pullback.fst (pullback.fst p beta) ib) :=
  (nativeIntersection_isPullback p beta ia ib f g H).isoPullback

@[reassoc] theorem nativeIntersectionIso_fst :
    (nativeIntersectionIso p beta ia ib f g H).hom ≫ pullback.fst _ _ =
      nativeIntersectionLeft p beta ia f :=
  (nativeIntersection_isPullback p beta ia ib f g H).isoPullback_hom_fst
@[reassoc] theorem nativeIntersectionIso_snd :
    (nativeIntersectionIso p beta ia ib f g H).hom ≫ pullback.snd _ _ =
      nativeIntersectionRight p beta ia ib f g H :=
  (nativeIntersection_isPullback p beta ia ib f g H).isoPullback_hom_snd
end VasiuICM
#print axioms VasiuICM.nativeIntersectionIso
#print axioms VasiuICM.nativeIntersectionIso_fst
#print axioms VasiuICM.nativeIntersectionIso_snd
#print axioms VasiuICM.nativeIntersection_isPullback

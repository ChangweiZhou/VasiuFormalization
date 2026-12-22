import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/- Pullback component identification with both literal projection readbacks.
   Generic categorical proof; no concrete model normalization is used. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe v u
variable {𝒞 : Type u} [Category.{v} 𝒞] [HasPullbacks 𝒞]
  {G V F P C K : 𝒞}
  (p : G ⟶ V) (beta : F ⟶ V) (ia : P ⟶ G) (pa : P ⟶ C)
  (ca : C ⟶ V) (ka : K ⟶ F) (va : K ⟶ C)
  (hpatch : ia ≫ p = pa ≫ ca) (H : IsPullback ka va beta ca)

include hpatch H

private theorem nativeComponent_outer :
    IsPullback (pullback.fst pa va) (pullback.snd pa va ≫ ka)
      (ia ≫ p) beta := by
  rw [hpatch]
  exact (IsPullback.of_hasPullback pa va).paste_vert H.flip

private def nativeComponentToTotal : pullback pa va ⟶ pullback p beta :=
  pullback.lift (pullback.fst pa va ≫ ia) (pullback.snd pa va ≫ ka)
    (by
      simpa only [Category.assoc] using!
        (nativeComponent_outer p beta ia pa ca ka va hpatch H).w)

private theorem nativeComponentToTotal_fst :
    nativeComponentToTotal p beta ia pa ca ka va hpatch H ≫ pullback.fst p beta =
      pullback.fst pa va ≫ ia := by
  exact pullback.lift_fst _ _ _

private theorem nativeComponentToTotal_snd :
    nativeComponentToTotal p beta ia pa ca ka va hpatch H ≫ pullback.snd p beta =
      pullback.snd pa va ≫ ka := by
  exact pullback.lift_snd _ _ _

private theorem nativeComponent_isPullback :
    IsPullback (nativeComponentToTotal p beta ia pa ca ka va hpatch H)
      (pullback.fst pa va) (pullback.fst p beta) ia := by
  have hout : IsPullback (pullback.fst pa va)
      (nativeComponentToTotal p beta ia pa ca ka va hpatch H ≫ pullback.snd p beta)
      (ia ≫ p) beta := by
    rw [nativeComponentToTotal_snd]
    exact nativeComponent_outer p beta ia pa ca ka va hpatch H
  exact (hout.of_bot
    (nativeComponentToTotal_fst p beta ia pa ca ka va hpatch H).symm
    (IsPullback.of_hasPullback p beta)).flip

/-- Identify a component of a pulled-back native cover with its scalar pullback. -/
def nativeCoverComponentIso :
    pullback (pullback.fst p beta) ia ≅ pullback pa va :=
  (nativeComponent_isPullback p beta ia pa ca ka va hpatch H).isoPullback.symm

@[reassoc] theorem nativeCoverComponentIso_fst :
    (nativeCoverComponentIso p beta ia pa ca ka va hpatch H).hom ≫
      pullback.fst pa va = pullback.snd (pullback.fst p beta) ia := by
  exact (nativeComponent_isPullback p beta ia pa ca ka va hpatch H).isoPullback_inv_snd

@[reassoc] theorem nativeCoverComponentIso_snd_ka :
    (nativeCoverComponentIso p beta ia pa ca ka va hpatch H).hom ≫
      pullback.snd pa va ≫ ka =
        pullback.fst (pullback.fst p beta) ia ≫ pullback.snd p beta := by
  have h := congrArg (fun f => f ≫ pullback.snd p beta)
    (nativeComponent_isPullback p beta ia pa ca ka va hpatch H).isoPullback_inv_fst
  simpa only [Category.assoc, nativeComponentToTotal_snd] using! h

end VasiuICM
#print axioms VasiuICM.nativeCoverComponentIso
#print axioms VasiuICM.nativeCoverComponentIso_fst
#print axioms VasiuICM.nativeCoverComponentIso_snd_ka

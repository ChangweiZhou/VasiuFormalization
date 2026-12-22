import RequestProject.Vasiu.KernelRelationTranslationOpenCover

/-! Actual arbitrary-test translation congruence after base change of a
proved graph quotient. The local cover is pulled from the ORIGINAL graph
isomorphism; no base-changed graph decomposition or fibre-point claim is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y T Z V : Scheme} (q : X ⟶ Y) (t : T ⟶ Y)
variable {I : Type} (a : I → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
variable (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable [IsIso (Sigma.desc l)]

def kernelGraphBaseChangeAction (i : I) : pullback q t ⟶ pullback q t :=
  pullback.map q t q t (a i) (𝟙 T) (𝟙 Y)
    ((Category.comp_id q).trans (ha i).symm) (by simp)

@[reassoc] theorem kernelGraphBaseChangeAction_fst (i : I) :
    kernelGraphBaseChangeAction q t a ha i ≫ pullback.fst q t =
      pullback.fst q t ≫ a i := by
  simp only [kernelGraphBaseChangeAction,pullback.map,pullback.lift_fst]

@[reassoc] theorem kernelGraphBaseChangeAction_snd (i : I) :
    kernelGraphBaseChangeAction q t a ha i ≫ pullback.snd q t =
      pullback.snd q t := by
  simp only [kernelGraphBaseChangeAction,pullback.map,pullback.lift_snd,Category.comp_id]

include hf hs in
theorem kernelGraphBaseChange_invariant_congruence
    (f : pullback q t ⟶ Z)
    (hinv : ∀ i, kernelGraphBaseChangeAction q t a ha i ≫ f = f)
    (u v : V ⟶ pullback q t)
    (huv : u ≫ pullback.snd q t = v ≫ pullback.snd q t) : u ≫ f = v ≫ f := by
  have h : (u ≫ pullback.fst q t) ≫ q = (v ≫ pullback.fst q t) ≫ q := by
    simp only [Category.assoc,pullback.condition]
    simpa only [Category.assoc] using! congrArg (fun k => k ≫ t) huv
  let C := kernelRelationTranslationOpenCover q l
    (u ≫ pullback.fst q t) (v ≫ pullback.fst q t) h
  apply C.hom_ext
  intro i
  have hfst := kernelRelationTranslationOpenCover_fst q l hf
    (u ≫ pullback.fst q t) (v ≫ pullback.fst q t) h i
  have hsnd := kernelRelationTranslationOpenCover_snd q a l hs
    (u ≫ pullback.fst q t) (v ≫ pullback.fst q t) h i
  have hloc : C.f i ≫ v = (C.f i ≫ u) ≫ kernelGraphBaseChangeAction q t a ha i := by
    apply pullback.hom_ext
    · simp only [Category.assoc,kernelGraphBaseChangeAction_fst]
      exact hsnd.trans (congrArg (fun k => k ≫ a i) hfst.symm)
    · simp only [Category.assoc,kernelGraphBaseChangeAction_snd]
      exact congrArg (C.f i ≫ ·) huv.symm
  rw [← Category.assoc,← Category.assoc,hloc]
  simp only [Category.assoc,hinv]

#print axioms kernelGraphBaseChangeAction
#print axioms kernelGraphBaseChange_invariant_congruence
end VasiuICM

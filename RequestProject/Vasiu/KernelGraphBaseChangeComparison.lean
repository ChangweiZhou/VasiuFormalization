import RequestProject.Vasiu.KernelGraphBaseChangeDescent
import RequestProject.Vasiu.KernelGraphInvariantDescent
import RequestProject.Vasiu.UniqueInvariantDescentComparison

/-! A source isomorphism respecting actual graph labels produces the unique
comparison with the literal pullback quotient. Both quotient universal
properties are derived here from the finite étale maps and graph isomorphisms;
no target comparison or base-change exactness assertion is an input. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {X Y T X' Y' : Scheme} (q : X ⟶ Y) (t : T ⟶ Y) (q' : X' ⟶ Y')
variable {I : Type} (a : I → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
variable (l : I → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)
variable (a' : I → (X' ⟶ X')) (ha' : ∀ i, a' i ≫ q' = q')
variable (l' : I → (X' ⟶ pullback q' q'))
variable (hf' : ∀ i, l' i ≫ pullback.fst q' q' = 𝟙 X')
variable (hs' : ∀ i, l' i ≫ pullback.snd q' q' = a' i)
variable [IsIso (Sigma.desc l)] [IsFinite q] [Etale q] [Surjective q]
variable [IsIso (Sigma.desc l')] [IsFinite q'] [Etale q'] [Surjective q']

include hf hs hf' hs' ha' in
theorem kernelGraphBaseChange_exists_iso
    (e : X' ≅ pullback q t)
    (he : ∀ i, a' i ≫ e.hom = e.hom ≫ kernelGraphBaseChangeAction q t a ha i) :
    ∃ E : Y' ≅ T, q' ≫ E.hom = e.hom ≫ pullback.snd q t ∧
      pullback.snd q t ≫ E.inv = e.inv ≫ q' := by
  exact uniqueInvariantDescentComparison_exists_iso e q' (pullback.snd q t)
    a' (kernelGraphBaseChangeAction q t a ha) ha'
    (kernelGraphBaseChangeAction_snd q t a ha) he
    (fun f hinv => kernelGraph_invariant_descent q' a' l' hf' hs' f hinv)
    (fun f hinv => kernelGraphBaseChange_descent q t a ha l hf hs f hinv)

#print axioms kernelGraphBaseChange_exists_iso
end VasiuICM

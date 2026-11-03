import RequestProject.Reuse.PinnedCompletionFGComplete

noncomputable section
namespace VasiuICM
variable (A K : Type*) [CommRing A] [CommRing K] (I : Ideal A) (hI : I.FG)

include hI in
theorem completionResidueHom_ext
    (f g : AdicCompletion I A →+* K)
    (hf : I.map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker f)
    (hg : I.map (algebraMap A (AdicCompletion I A)) ≤ RingHom.ker g)
    (he : f.comp (algebraMap A (AdicCompletion I A)) =
      g.comp (algebraMap A (AdicCompletion I A))) : f = g := by
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I x)
  have hz : x - algebraMap A (AdicCompletion I A) a ∈
      I.map (algebraMap A (AdicCompletion I A)) := by
    rw [← PinnedCompletion.ker_evalOne_eq_map I hI]
    change AdicCompletion.evalOneₐ I (x - algebraMap A (AdicCompletion I A) a) = 0
    rw [map_sub, AlgHom.commutes]
    exact sub_eq_zero.mpr ha.symm
  have hfx := hf hz
  have hgx := hg hz
  change f (x - algebraMap A (AdicCompletion I A) a) = 0 at hfx
  change g (x - algebraMap A (AdicCompletion I A) a) = 0 at hgx
  rw [map_sub, sub_eq_zero] at hfx hgx
  exact hfx.trans ((RingHom.congr_fun he a).trans hgx.symm)
end VasiuICM
#print axioms VasiuICM.completionResidueHom_ext

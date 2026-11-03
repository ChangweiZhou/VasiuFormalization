import RequestProject.Reuse.CompletionExtendedMaximalIdeal

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I : Ideal A)

/-- Exact residue quotient comparison from the produced evaluation kernel. -/
def completionExtendedResidueEquiv (hI : I.FG) :
    (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A))) ≃+* (A ⧸ I) :=
  (Ideal.quotEquivOfEq (PinnedCompletion.ker_evalOne_eq_map I hI).symm).trans
    ((AdicCompletion.evalOneₐ I).toRingHom.quotientKerEquivOfSurjective
      (AdicCompletion.evalOneₐ_surjective I))

theorem completionExtendedResidueEquiv_mk (hI : I.FG) (x : AdicCompletion I A) :
    completionExtendedResidueEquiv A I hI (Ideal.Quotient.mk _ x) =
      AdicCompletion.evalOneₐ I x := rfl

theorem completionExtendedResidueEquiv_algebraMap (hI : I.FG) (a : A) :
    completionExtendedResidueEquiv A I hI
      (Ideal.Quotient.mk _ (algebraMap A (AdicCompletion I A) a)) =
        Ideal.Quotient.mk I a := by
  rw [completionExtendedResidueEquiv_mk, AlgHom.commutes]
  rfl
end VasiuICM
#print axioms VasiuICM.completionExtendedResidueEquiv
#print axioms VasiuICM.completionExtendedResidueEquiv_mk
#print axioms VasiuICM.completionExtendedResidueEquiv_algebraMap

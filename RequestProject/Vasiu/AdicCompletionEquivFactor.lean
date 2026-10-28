import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! Native completion readback through an actual linear equivalence and
factorization. No exactness or cohomology hypothesis is hidden. -/
noncomputable section
universe u
namespace VasiuICM
variable {R A B M : Type u} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup M] [Module R M]

theorem adicCompletion_equiv_symm_factor (I : Ideal R)
    (e : A ≃ₗ[R] B) (i : B →ₗ[R] M) (f : A →ₗ[R] M)
    (hf : i.comp e.toLinearMap = f) (x : AdicCompletion I B) :
    AdicCompletion.map I f ((AdicCompletion.congr I e).symm x) = AdicCompletion.map I i x := by
  rw [← hf, ← AdicCompletion.map_comp, LinearMap.comp_apply]
  change AdicCompletion.map I i ((AdicCompletion.congr I e) ((AdicCompletion.congr I e).symm x)) = _
  rw [LinearEquiv.apply_symm_apply]

end VasiuICM
#print axioms VasiuICM.adicCompletion_equiv_symm_factor

import RequestProject.Vasiu.DVRPolynomialClosedFibreRegularity

noncomputable section
open IsLocalRing Polynomial
namespace VasiuICM
variable (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem dvrPolynomial_exists_two_generators_prescribed
    (r : O) (hr : maximalIdeal O = Ideal.span {r})
    (q : Ideal O[X]) (hmq : (maximalIdeal O).map Polynomial.C ≤ q) :
    ∃ f : O[X], q = Ideal.span {Polynomial.C r, f} := by
  classical
  let F : O[X] →+* (ResidueField O)[X] := Polynomial.mapRingHom (residue O)
  have hF : Function.Surjective F := Polynomial.map_surjective _ residue_surjective
  have hker : RingHom.ker F = (maximalIdeal O).map Polynomial.C := by
    simp only [F, Polynomial.ker_mapRingHom, ker_residue]
  obtain ⟨f, hf⟩ := hF (Submodule.IsPrincipal.generator (q.map F))
  have himage : (Ideal.span ({f} : Set O[X])).map F = q.map F := by
    rw [Ideal.map_span, Set.image_singleton, hf]
    exact Ideal.span_singleton_generator (q.map F)
  have heq := (Ideal.map_eq_iff_sup_ker_eq_of_surjective F hF).mp himage
  rw [hker, sup_eq_left.mpr hmq] at heq
  refine ⟨f, ?_⟩
  calc
    q = Ideal.span {f} ⊔ (maximalIdeal O).map Polynomial.C := heq.symm
    _ = Ideal.span {f} ⊔ Ideal.span {Polynomial.C r} := by
      rw [hr, Ideal.map_span, Set.image_singleton]
    _ = Ideal.span {Polynomial.C r, f} := by rw [Ideal.span_insert, sup_comm]
end VasiuICM
#print axioms VasiuICM.dvrPolynomial_exists_two_generators_prescribed

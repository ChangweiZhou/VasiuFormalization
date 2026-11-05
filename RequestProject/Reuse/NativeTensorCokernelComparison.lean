import RequestProject.Reuse.RingHomScalarExtensionData
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Isomorphisms

/-! Native target-linear tensor/cokernel comparison.
Reuses installed tensor right exactness and first-isomorphism theorem, with no flatness.
For later Lau §8.5 use coker(g) of an isogeny, not the E-torsion coker(phi) of a window. -/
noncomputable section
namespace VasiuICM
universe uR uS uM uN

theorem ringHomTensor_exists_cokernelComparison :
    ∀ (R : Type uR) (S : Type uS) [CommRing R] [CommRing S] (f : R →+* S)
      (M : Type uM) (N : Type uN) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (g : M →ₗ[R] N),
    letI := ringHomTensorAddCommGroup R S f M
    letI := ringHomTensorAddCommGroup R S f N
    letI := ringHomTensorAddCommGroup R S f (N ⧸ LinearMap.range g)
    letI := ringHomTensorTargetModule R S f M
    letI := ringHomTensorTargetModule R S f N
    letI := ringHomTensorTargetModule R S f (N ⧸ LinearMap.range g)
    ∃ C : (ringHomTensorCarrier R S f N ⧸ LinearMap.range (ringHomTensorMap R S f M N g)) ≃ₗ[S]
      ringHomTensorCarrier R S f (N ⧸ LinearMap.range g),
      (∀ z : ringHomTensorCarrier R S f N,
        C (Submodule.Quotient.mk z) =
          ringHomTensorMap R S f N (N ⧸ LinearMap.range g) (LinearMap.range g).mkQ z) ∧
      (∀ (s : S) (n : N),
        C (Submodule.Quotient.mk (ringHomTensorTmul R S f N s n)) =
          ringHomTensorTmul R S f (N ⧸ LinearMap.range g) s (Submodule.Quotient.mk n)) ∧
      (∀ (s : S) (n : N),
        C.symm (ringHomTensorTmul R S f (N ⧸ LinearMap.range g) s (Submodule.Quotient.mk n)) =
          Submodule.Quotient.mk (ringHomTensorTmul R S f N s n)) := by
  intro R S _ _ f M N _ _ _ _ g
  letI := ringHomTensorAddCommGroup R S f M
  letI := ringHomTensorAddCommGroup R S f N
  letI := ringHomTensorAddCommGroup R S f (N ⧸ LinearMap.range g)
  letI := ringHomTensorTargetModule R S f M
  letI := ringHomTensorTargetModule R S f N
  letI := ringHomTensorTargetModule R S f (N ⧸ LinearMap.range g)
  letI := f.toAlgebra
  let tg := ringHomTensorMap R S f M N g
  let tq := ringHomTensorMap R S f N (N ⧸ LinearMap.range g) (LinearMap.range g).mkQ
  have hex : Function.Exact tg tq := by
    change Function.Exact (g.baseChange S) ((LinearMap.range g).mkQ.baseChange S)
    exact lTensor_exact S (LinearMap.exact_map_mkQ_range g) (Submodule.mkQ_surjective _)
  have hs : Function.Surjective tq := by
    change Function.Surjective ((LinearMap.range g).mkQ.baseChange S)
    exact LinearMap.lTensor_surjective S (Submodule.mkQ_surjective _)
  have hk : LinearMap.ker tq = LinearMap.range tg := LinearMap.exact_iff.mp hex
  let C := (Submodule.quotEquivOfEq _ _ hk.symm).trans (tq.quotKerEquivOfSurjective hs)
  have hC (z : ringHomTensorCarrier R S f N) : C (Submodule.Quotient.mk z) = tq z := rfl
  refine ⟨C, hC, ?_, ?_⟩
  · intro s n
    exact hC (ringHomTensorTmul R S f N s n)
  · intro s n
    apply C.injective
    rw [LinearEquiv.apply_symm_apply, hC]
    rfl

end VasiuICM
#print axioms VasiuICM.ringHomTensor_exists_cokernelComparison

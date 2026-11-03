import RequestProject.Reuse.BasisReductionLinearMap

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {ι : Type*} (b : Module.Basis ι A M) (c : Module.Basis ι B N) (r : M →ₛₗ[f] N)

def basisReductionLinearEquiv (hr : ∀ i, r (b i) = c i) (U : M ≃ₗ[A] M) : N ≃ₗ[B] N := by
  let g := basisReductionLinearMap A B f M N b c r U.toLinearMap
  let h := basisReductionLinearMap A B f M N b c r U.symm.toLinearMap
  have hl : h.comp g = LinearMap.id := by
    apply c.ext
    intro i
    change h (g (c i)) = c i
    rw [basisReductionLinearMap_basis,basisReductionLinearMap_reduction A B f M N b c r hr]
    change r (U.symm (U (b i))) = c i
    rw [U.symm_apply_apply,hr]
  have hh : g.comp h = LinearMap.id := by
    apply c.ext
    intro i
    change g (h (c i)) = c i
    rw [basisReductionLinearMap_basis,basisReductionLinearMap_reduction A B f M N b c r hr]
    change r (U (U.symm (b i))) = c i
    rw [U.apply_symm_apply,hr]
  exact { g with
    invFun := h
    left_inv := fun v => congrArg (fun m => m v) hl
    right_inv := fun v => congrArg (fun m => m v) hh }

theorem basisReductionLinearEquiv_reduction (hr : ∀ i, r (b i) = c i) (U : M ≃ₗ[A] M) (v : M) :
    basisReductionLinearEquiv A B f M N b c r hr U (r v) = r (U v) :=
  basisReductionLinearMap_reduction A B f M N b c r hr U.toLinearMap v

end VasiuICM

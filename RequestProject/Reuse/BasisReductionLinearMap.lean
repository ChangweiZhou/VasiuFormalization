import RequestProject.Reuse.BasisSemilinearReductionLift

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (f : A →+* B)
  (M N : Type*) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  {ι : Type*} (b : Module.Basis ι A M) (c : Module.Basis ι B N) (r : M →ₛₗ[f] N)

def basisReductionLinearMap (U : M →ₗ[A] M) : N →ₗ[B] N :=
  c.constr B (fun i => r (U (b i)))

theorem basisReductionLinearMap_basis (U : M →ₗ[A] M) (i : ι) :
    basisReductionLinearMap A B f M N b c r U (c i) = r (U (b i)) :=
  c.constr_basis B _ i

theorem basisReductionLinearMap_reduction (hr : ∀ i, r (b i) = c i) (U : M →ₗ[A] M) (v : M) :
    basisReductionLinearMap A B f M N b c r U (r v) = r (U v) := by
  have h : (basisReductionLinearMap A B f M N b c r U).comp r = r.comp U := by
    apply b.ext
    intro i
    change basisReductionLinearMap A B f M N b c r U (r (b i)) = r (U (b i))
    rw [hr,basisReductionLinearMap_basis]
  exact congrArg (fun m => m v) h

end VasiuICM

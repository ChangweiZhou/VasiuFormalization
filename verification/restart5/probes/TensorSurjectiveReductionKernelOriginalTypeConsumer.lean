import RequestProject.Reuse.TensorSurjectiveReductionKernel
noncomputable section
open TensorProduct
namespace VasiuICM
namespace TensorSurjectiveReductionKernelOriginalConsumer
universe uR uS uB uP uV
variable (R : Type uR) (S : Type uS) (B : Type uB)
  [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]
  (c : S →ₐ[R] B)
  (P : Type uP) [AddCommGroup P] [Module R P]
  (V : Type uV) [AddCommGroup V] [Module R V]
  (d : P →ₗ[R] V)

def tensorSurjectiveReduction_originalType : (S ⊗[R] P) →ₛₗ[c.toRingHom] (B ⊗[R] V) := by
  exact VasiuICM.tensorSurjectiveReduction R S B c P V d

theorem tensorSurjectiveReduction_tmul_originalType (s : S) (x : P) :
    tensorSurjectiveReduction R S B c P V d (s ⊗ₜ[R] x) =
      c s ⊗ₜ[R] d x := by
  exact VasiuICM.tensorSurjectiveReduction_tmul R S B c P V d s x

theorem tensorSurjectiveReduction_surjective_originalType (hc : Function.Surjective c)
    (hd : Function.Surjective d) :
    Function.Surjective (tensorSurjectiveReduction R S B c P V d) := by
  exact VasiuICM.tensorSurjectiveReduction_surjective R S B c P V d hc hd

theorem tensorSurjectiveReduction_kernel_originalType (hc : Function.Surjective c)
    (hd : Function.Surjective d) (Q : Submodule R P) (hQ : Q = LinearMap.ker d) :
    LinearMap.range (Q.subtype.baseChange S) ⊔
      RingHom.ker c.toRingHom • (⊤ : Submodule S (S ⊗[R] P)) =
    LinearMap.ker (tensorSurjectiveReduction R S B c P V d) := by
  exact VasiuICM.tensorSurjectiveReduction_kernel R S B c P V d hc hd Q hQ

end TensorSurjectiveReductionKernelOriginalConsumer
end VasiuICM

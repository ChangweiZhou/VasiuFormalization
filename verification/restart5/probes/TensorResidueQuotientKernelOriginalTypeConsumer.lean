import RequestProject.Reuse.TensorResidueQuotientKernel
noncomputable section
open TensorProduct
open VasiuICM
namespace TensorResidueQuotientKernelOriginalConsumer
universe uR uS uA uP
variable (R : Type uR) (S : Type uS) (A : Type uA)
  [CommRing R] [CommRing S] [CommRing A] [Algebra R S] [Algebra R A]
  (c : S →ₐ[R] A) (P : Type uP) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) [Module A (P ⧸ Q)]
  (E : (A ⊗[R] (P ⧸ Q)) ≃ₗ[R] (P ⧸ Q))
  (hE : ∀ (a : A) (z : P ⧸ Q), E (a ⊗ₜ[R] z) = a • z)
def tensorResidueQuotientLinear_originalType : (S ⊗[R] P) →ₗ[R] (P ⧸ Q) := by
  exact VasiuICM.tensorResidueQuotientLinear R S A c P Q E

include hE in
theorem tensorResidueQuotientLinear_tmul_originalType (s : S) (x : P) :
    tensorResidueQuotientLinear R S A c P Q E (s ⊗ₜ[R] x) = c s • Q.mkQ x := by
  exact VasiuICM.tensorResidueQuotientLinear_tmul R S A c P Q E hE s x

include hE in
def tensorResidueQuotientReduction_originalType : (S ⊗[R] P) →ₛₗ[c.toRingHom] (P ⧸ Q) := by
  exact VasiuICM.tensorResidueQuotientReduction R S A c P Q E hE

include hE in
theorem tensorResidueQuotientReduction_tmul_originalType (s : S) (x : P) :
    tensorResidueQuotientReduction R S A c P Q E hE (s ⊗ₜ[R] x) = c s • Q.mkQ x := by
  exact VasiuICM.tensorResidueQuotientReduction_tmul R S A c P Q E hE s x

include hE in
theorem tensorResidueQuotientReduction_surjective_originalType (hc : Function.Surjective c) :
    Function.Surjective (tensorResidueQuotientReduction R S A c P Q E hE) := by
  exact VasiuICM.tensorResidueQuotientReduction_surjective R S A c P Q E hE hc

include hE in
theorem tensorResidueQuotientReduction_kernel_originalType (hc : Function.Surjective c) :
    LinearMap.range (Q.subtype.baseChange S) ⊔
      (RingHom.ker c.toRingHom) • (⊤ : Submodule S (S ⊗[R] P)) =
    LinearMap.ker (tensorResidueQuotientReduction R S A c P Q E hE) := by
  exact VasiuICM.tensorResidueQuotientReduction_kernel R S A c P Q E hE hc

end TensorResidueQuotientKernelOriginalConsumer

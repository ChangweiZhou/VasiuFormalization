import RequestProject.Reuse.SemilinearResidueQuotientEquiv
attribute [local instance] RingHomInvPair.of_ringEquiv
noncomputable section
attribute [local instance] RingHomInvPair.of_ringEquiv
open VasiuICM
namespace SemilinearResidueQuotientEquivOriginalConsumer
universe uS uA uM uN
variable (S : Type uS) (A : Type uA) [CommRing S] [CommRing A]
  (c : S →+* A) (hc : Function.Surjective c)
  (M : Type uM) [AddCommGroup M] [Module S M]
  (N : Type uN) [AddCommGroup N] [Module A N]
  (r : M →ₛₗ[c] N) (hr : Function.Surjective r)
  (Q : Submodule S M) (hQ : Q = LinearMap.ker r)
  (hIQ : (RingHom.ker c) • (⊤ : Submodule S M) ≤ Q)
def semilinearResidueQuotientEquiv_originalType :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    (M ⧸ Q) ≃ₛₗ[RingHomClass.toRingHom (c.quotientKerEquivOfSurjective hc)] N := by
  exact VasiuICM.semilinearResidueQuotientEquiv S A c hc M N r hr Q hQ hIQ

theorem semilinearResidueQuotientEquiv_mk_originalType (x : M) :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    semilinearResidueQuotientEquiv S A c hc M N r hr Q hQ hIQ (Submodule.Quotient.mk x) = r x := by
  exact VasiuICM.semilinearResidueQuotientEquiv_mk S A c hc M N r hr Q hQ hIQ x

include hc hr hQ in
theorem semilinearResidueQuotient_projective_originalType [Module.Projective A N] :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    Module.Projective (S ⧸ RingHom.ker c) (M ⧸ Q) := by
  exact VasiuICM.semilinearResidueQuotient_projective S A c hc M N r hr Q hQ hIQ

end SemilinearResidueQuotientEquivOriginalConsumer

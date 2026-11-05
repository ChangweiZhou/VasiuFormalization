import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Projective
noncomputable section
attribute [local instance] RingHomInvPair.of_ringEquiv
namespace VasiuICM
universe uS uA uM uN
variable (S : Type uS) (A : Type uA) [CommRing S] [CommRing A]
  (c : S →+* A) (hc : Function.Surjective c)
  (M : Type uM) [AddCommGroup M] [Module S M]
  (N : Type uN) [AddCommGroup N] [Module A N]
  (r : M →ₛₗ[c] N) (hr : Function.Surjective r)
  (Q : Submodule S M) (hQ : Q = LinearMap.ker r)
  (hIQ : (RingHom.ker c) • (⊤ : Submodule S M) ≤ Q)
/-- The quotient keeps its native residue action; the target keeps its original A-action. -/
def semilinearResidueQuotientEquiv :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    (M ⧸ Q) ≃ₛₗ[RingHomClass.toRingHom (c.quotientKerEquivOfSurjective hc)] N := by
  letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ
  letI := Module.compHom N c
  let f : M →ₗ[S] N := { r.toAddHom with map_smul' := r.map_smulₛₗ }
  let e : (M ⧸ Q) ≃ₗ[S] N :=
    (Submodule.quotEquivOfEq Q (LinearMap.ker f) hQ).trans (f.quotKerEquivOfSurjective hr)
  refine { e.toAddEquiv with map_smul' := ?_ }
  intro a z
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
  change e (s • z) = c s • e z
  exact e.map_smul s z

theorem semilinearResidueQuotientEquiv_mk (x : M) :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    semilinearResidueQuotientEquiv S A c hc M N r hr Q hQ hIQ (Submodule.Quotient.mk x) = r x := by
  letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ
  rfl

include hc hr hQ in
theorem semilinearResidueQuotient_projective [Module.Projective A N] :
    letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ;
    Module.Projective (S ⧸ RingHom.ker c) (M ⧸ Q) := by
  letI := originalSubmoduleQuotientModule S M (RingHom.ker c) Q hIQ
  exact Module.Projective.of_ringEquiv (c.quotientKerEquivOfSurjective hc).symm
    (semilinearResidueQuotientEquiv S A c hc M N r hr Q hQ hIQ).symm
end VasiuICM

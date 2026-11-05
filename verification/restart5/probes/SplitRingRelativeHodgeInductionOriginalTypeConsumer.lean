import RequestProject.Reuse.SplitRingRelativeHodgeInduction
noncomputable section
open TensorProduct
namespace SplitRingRelativeHodgeInductionOriginalConsumer
open VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (I : Ideal S)
  (hI : ∀ a ∈ I, i (ε a) ∈ I)

include hI
theorem consume_splitRingRelativeHodge_induction :
    letI := i.toAlgebra;
    letI := Module.compHom S i;
    letI := Module.compHom (RingHom.ker ε) i;
    letI := ringHomTensorAddCommGroup R S i Q;
    letI := ringHomTensorTargetModule R S i Q;
    letI := ringHomTensorAddCommGroup R S i P;
    letI := ringHomTensorSourceModule R S i P;
    letI := ringHomTensorTargetModule R S i P;
    let QS : Submodule S (ringHomTensorCarrier R S i P) :=
      LinearMap.range (ringHomTensorMap R S i Q P Q.subtype) ⊔
        I • (⊤ : Submodule S (ringHomTensorCarrier R S i P));
    ∀ (H : (RingHom.ker ε) ⊗[R] P → Prop),
      H 0 →
      (∀ x y, H x → H y → H (x + y)) →
      (∀ (k : RingHom.ker ε) (q : Q), H (k ⊗ₜ[R] (q : P))) →
      (∀ (k : RingHom.ker ε) (x : P), (k : S) ∈ I → H (k ⊗ₜ[R] x)) →
      ∀ y : (RingHom.ker ε) ⊗[R] P,
        splitRingReductionTensorKernelInclusion R S i ε h P y ∈ QS → H y := by
  exact VasiuICM.splitRingRelativeHodge_induction R S i ε h P Q I hI
end SplitRingRelativeHodgeInductionOriginalConsumer

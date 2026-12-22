import RequestProject.Reuse.SplitRingRelativeProjection
import RequestProject.Reuse.RingHomTensorRelativeHodge

noncomputable section
open TensorProduct
namespace VasiuICM
variable (R S : Type*) [CommRing R] [CommRing S]
  (i : R →+* S) (ε : S →+* R) (h : ε.comp i = RingHom.id R)
  (P : Type*) [AddCommGroup P] [Module R P]
  (Q : Submodule R P) (I : Ideal S)
  (hI : ∀ a ∈ I, i (ε a) ∈ I)

include hI
/-- Additive generation of the actual relative Hodge preimage, derived by split projection. -/
theorem splitRingRelativeHodge_induction :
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
  letI := i.toAlgebra
  letI := Module.compHom S i
  letI := Module.compHom (RingHom.ker ε) i
  letI := ringHomTensorAddCommGroup R S i Q
  letI := ringHomTensorTargetModule R S i Q
  letI := ringHomTensorAddCommGroup R S i P
  letI := ringHomTensorSourceModule R S i P
  letI := ringHomTensorTargetModule R S i P
  dsimp only
  intro H hzero hadd hq hi y hy
  let π := splitRingRelativeProjectionTensor R S i ε h P
  have hleft : ∀ z ∈ LinearMap.range (ringHomTensorMap R S i Q P Q.subtype), H (π z) := by
    intro z hz
    obtain ⟨v, rfl⟩ := hz
    induction v using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using! hzero
    | tmul s q =>
      change H (splitRingRelativeProjection R S i ε h s ⊗ₜ[R] (q : P))
      exact hq _ q
    | add v w hv hw =>
      rw [map_add, map_add]
      exact hadd _ _ hv hw
  have hright : ∀ z ∈ I • (⊤ : Submodule S (ringHomTensorCarrier R S i P)), H (π z) := by
    intro z hz
    refine Submodule.smul_induction_on' hz ?_ ?_
    · intro a ha v _
      induction v using TensorProduct.induction_on with
      | zero => simpa only [smul_zero, map_zero] using! hzero
      | tmul s x =>
        change H (splitRingRelativeProjection R S i ε h (a * s) ⊗ₜ[R] x)
        exact hi _ x (splitRingRelativeProjection_mem R S i ε h I hI (a * s)
          (I.mul_mem_right s ha))
      | add v w hv hw =>
        rw [smul_add, map_add]
        exact hadd _ _ (hv (Submodule.mem_top)) (hw (Submodule.mem_top))
    · intro x hx z hz ihx ihz
      rw [map_add]
      exact hadd _ _ ihx ihz
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hy
  have hy' : H (π (splitRingReductionTensorKernelInclusion R S i ε h P y)) := by
    rw [← huv, map_add]
    exact hadd _ _ (hleft u hu) (hright v hv)
  simpa only [π, splitRingRelativeProjectionTensor_leftInverse R S i ε h P y] using! hy'
end VasiuICM

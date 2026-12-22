import RequestProject.Reuse.RingHomTensorIdealTransport
import RequestProject.Reuse.TwistedVerschiebungOppositeRecurrence
noncomputable section
namespace VasiuICM
universe uR uP
variable (R : Type uR) [CommRing R] (σ : R →+* R)
  (P : Type uP) [AddCommGroup P] [Module R P]
  (I J : Ideal R) (hIJ : I ≤ Ideal.comap σ J)
include hIJ
theorem twistedVerschiebungIterate_range_ideal_succ :
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  ∀ (V : P →ₗ[R] (ringHomTensorCarrier R R σ P)) (n : ℕ),
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  LinearMap.range (twistedVerschiebungIterate R σ P V n) ≤ I • (⊤ : Submodule R (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)) →
    LinearMap.range (twistedVerschiebungIterate R σ P V (n+1)) ≤ J • (⊤ : Submodule R (ringHomTensorCarrier R R (twistedCoefficientPower R σ (n+1)) P)) := by
  letI := ringHomTensorAddCommGroup R R σ P
  letI := ringHomTensorTargetModule R R σ P
  intro V n
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ n) P
  letI := ringHomTensorAddCommGroup R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorTargetModule R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)
  letI := ringHomTensorAddCommGroup R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorTargetModule R R (σ.comp (twistedCoefficientPower R σ n)) P
  letI := ringHomTensorAddCommGroup R R (twistedCoefficientPower R σ (n+1)) P
  letI := ringHomTensorTargetModule R R (twistedCoefficientPower R σ (n+1)) P
  intro hrange
  have hmap : ∀ z : (ringHomTensorCarrier R R σ P),
      (ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)) z ∈ J • (⊤ : Submodule R (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P))) := by
    intro z
    letI := σ.toAlgebra
    induction z using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using!
        (Submodule.zero_mem (J • (⊤ : Submodule R (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)))))
    | add z z' hz hz' =>
        simpa only [map_add] using!
          Submodule.add_mem (J • (⊤ : Submodule R (ringHomTensorCarrier R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P)))) hz hz'
    | tmul a x =>
        change (ringHomTensorMap R R σ P (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) (twistedVerschiebungIterate R σ P V n)) (ringHomTensorTmul R R σ P a x) ∈ _
        rw [ringHomTensorMap_tmul]
        exact ringHomTensorTmul_mem_ideal_of_mem R R σ (ringHomTensorCarrier R R (twistedCoefficientPower R σ n) P) I J hIJ a
          ((twistedVerschiebungIterate R σ P V n) x) (hrange ⟨x, rfl⟩)
  rintro _ ⟨x, rfl⟩
  rw [twistedVerschiebungIterate_succ_outer]
  have hz := hmap (V x)
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro r hr y _
    rw [(twistedCoefficientOuterFlatten R σ P n).map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro y z hy hz
    rw [(twistedCoefficientOuterFlatten R σ P n).map_add]
    exact Submodule.add_mem _ hy hz
end VasiuICM
set_option pp.universes true
#check @VasiuICM.twistedVerschiebungIterate_range_ideal_succ
#print axioms VasiuICM.twistedVerschiebungIterate_range_ideal_succ

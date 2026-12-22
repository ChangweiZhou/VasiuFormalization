import RequestProject.Reuse.FlatCyclicAnnihilator

noncomputable section
namespace VasiuICM
open TensorProduct
variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
variable (M : Type*) [AddCommGroup M] [Module A M]

/-- Freeze the canonical target-ring action before source and target rings are identified. -/
def scalarExtensionTargetModule : Module B (B ⊗[A] M) :=
  TensorProduct.leftModule (R := A) (R'' := B) (M := B) (N := M)

theorem scalarExtensionTarget_smul (b b' : B) (m : M) :
    @SMul.smul B (B ⊗[A] M) (scalarExtensionTargetModule A B M).toSMul b (b' ⊗ₜ[A] m) =
      (b * b') ⊗ₜ[A] m := rfl

theorem scalarExtensionTarget_balance (a : A) (b : B) (m : M) :
    (algebraMap A B a * b) ⊗ₜ[A] m = b ⊗ₜ[A] (a • m) := by
  simpa only [Algebra.smul_def] using! (TensorProduct.smul_tmul a b m)

theorem scalarExtensionTarget_cyclicAnnihilator [Module.Flat A B] (c : M) :
    letI := scalarExtensionTargetModule A B M
    Ideal.map (algebraMap A B) (LinearMap.ker (LinearMap.toSpanSingleton A M c)) =
      LinearMap.ker (LinearMap.toSpanSingleton B (B ⊗[A] M) ((1 : B) ⊗ₜ[A] c)) := by
  exact flat_cyclicAnnihilator_map A B M c
end VasiuICM
#print axioms VasiuICM.scalarExtensionTargetModule
#print axioms VasiuICM.scalarExtensionTarget_smul
#print axioms VasiuICM.scalarExtensionTarget_balance
#print axioms VasiuICM.scalarExtensionTarget_cyclicAnnihilator

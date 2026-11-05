import RequestProject.Reuse.TensorSurjectiveReductionKernel
import RequestProject.Reuse.TensorResidueTargetEquiv
import RequestProject.Reuse.WittCharPFullCoefficientReduction
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uP uB
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)


variable (B : Type uB) [CommRing B] (f : A →+* B)

def wittCharPFullCommonReduction :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := f.toAlgebra;
  (ringHomTensorCarrier (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)) →ₛₗ[(WittVector.constantCoeff : (WittVector p B) →+* B)] (B ⊗[A] (P ⧸ Q)) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := f.toAlgebra
  letI := (WittVector.map (p := p) f).toAlgebra
  letI := (WittVector.constantCoeff : (WittVector p A) →+* A).toAlgebra
  letI := (f.comp (WittVector.constantCoeff : (WittVector p A) →+* A)).toAlgebra
  letI : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Module.compHom (P ⧸ Q) (WittVector.constantCoeff : (WittVector p A) →+* A)
  letI : IsScalarTower (WittVector p A) A (P ⧸ Q) := ⟨fun r a v => mul_smul ((WittVector.constantCoeff : (WittVector p A) →+* A) r) a v⟩
  letI : Algebra.IsEpi (WittVector p A) A := Algebra.isEpi_of_surjective_algebraMap (WittVector p A) A (WittVector.constantCoeff_surjective p)
  let c : (WittVector p B) →ₐ[(WittVector p A)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let d : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (P ⧸ Q) := { (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).toAddHom with map_smul' := (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).map_smulₛₗ }
  let E := tensorResidueTargetEquiv (WittVector p A) A B (P ⧸ Q)
  exact E.toLinearMap.comp (tensorSurjectiveReduction (WittVector p A) (WittVector p B) B c (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (P ⧸ Q) d)

theorem wittCharPFullCommonReduction_tmul :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := f.toAlgebra;
  ∀ (w : (WittVector p B)) (y : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)), wittCharPFullCommonReduction p A k ρ hρ n hn P Q hIP B f (ringHomTensorTmul (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) w y) = (WittVector.constantCoeff : (WittVector p B) →+* B) w ⊗ₜ[A] (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP) y := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := f.toAlgebra
  letI := (WittVector.map (p := p) f).toAlgebra
  letI := (WittVector.constantCoeff : (WittVector p A) →+* A).toAlgebra
  letI := (f.comp (WittVector.constantCoeff : (WittVector p A) →+* A)).toAlgebra
  letI : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Module.compHom (P ⧸ Q) (WittVector.constantCoeff : (WittVector p A) →+* A)
  letI : IsScalarTower (WittVector p A) A (P ⧸ Q) := ⟨fun r a v => mul_smul ((WittVector.constantCoeff : (WittVector p A) →+* A) r) a v⟩
  letI : Algebra.IsEpi (WittVector p A) A := Algebra.isEpi_of_surjective_algebraMap (WittVector p A) A (WittVector.constantCoeff_surjective p)
  let c : (WittVector p B) →ₐ[(WittVector p A)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let d : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (P ⧸ Q) := { (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).toAddHom with map_smul' := (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).map_smulₛₗ }
  let E := tensorResidueTargetEquiv (WittVector p A) A B (P ⧸ Q)
  intro w y
  exact tensorResidueTargetEquiv_tmul (WittVector p A) A B (P ⧸ Q) ((WittVector.constantCoeff : (WittVector p B) →+* B) w) (d y)

theorem wittCharPFullCommonReduction_surjective :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := f.toAlgebra;
  Function.Surjective (wittCharPFullCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := f.toAlgebra
  letI := (WittVector.map (p := p) f).toAlgebra
  letI := (WittVector.constantCoeff : (WittVector p A) →+* A).toAlgebra
  letI := (f.comp (WittVector.constantCoeff : (WittVector p A) →+* A)).toAlgebra
  letI : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Module.compHom (P ⧸ Q) (WittVector.constantCoeff : (WittVector p A) →+* A)
  letI : IsScalarTower (WittVector p A) A (P ⧸ Q) := ⟨fun r a v => mul_smul ((WittVector.constantCoeff : (WittVector p A) →+* A) r) a v⟩
  letI : Algebra.IsEpi (WittVector p A) A := Algebra.isEpi_of_surjective_algebraMap (WittVector p A) A (WittVector.constantCoeff_surjective p)
  let c : (WittVector p B) →ₐ[(WittVector p A)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let d : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (P ⧸ Q) := { (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).toAddHom with map_smul' := (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).map_smulₛₗ }
  let E := tensorResidueTargetEquiv (WittVector p A) A B (P ⧸ Q)
  exact E.surjective.comp (tensorSurjectiveReduction_surjective (WittVector p A) (WittVector p B) B c (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (P ⧸ Q) d (WittVector.constantCoeff_surjective p) (wittCharPFullCoefficientReduction_surjective p A k ρ hρ n hn P Q hIP))

theorem wittCharPFullCommonReduction_kernel :
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q;
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)));
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P);
  letI := f.toAlgebra;
  (LinearMap.range (ringHomTensorMap (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))).subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))) = LinearMap.ker (wittCharPFullCommonReduction p A k ρ hρ n hn P Q hIP B f) := by
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorAddCommGroup (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))
  letI := ringHomTensorTargetModule (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)
  letI := f.toAlgebra
  letI := (WittVector.map (p := p) f).toAlgebra
  letI := (WittVector.constantCoeff : (WittVector p A) →+* A).toAlgebra
  letI := (f.comp (WittVector.constantCoeff : (WittVector p A) →+* A)).toAlgebra
  letI : IsScalarTower (WittVector p A) A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI := Module.compHom (P ⧸ Q) (WittVector.constantCoeff : (WittVector p A) →+* A)
  letI : IsScalarTower (WittVector p A) A (P ⧸ Q) := ⟨fun r a v => mul_smul ((WittVector.constantCoeff : (WittVector p A) →+* A) r) a v⟩
  letI : Algebra.IsEpi (WittVector p A) A := Algebra.isEpi_of_surjective_algebraMap (WittVector p A) A (WittVector.constantCoeff_surjective p)
  let c : (WittVector p B) →ₐ[(WittVector p A)] B := { (WittVector.constantCoeff : (WittVector p B) →+* B) with commutes' := fun _ => rfl }
  let d : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) →ₗ[(WittVector p A)] (P ⧸ Q) := { (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).toAddHom with map_smul' := (wittCharPFullCoefficientReduction p A k ρ hρ n hn P Q hIP).map_smulₛₗ }
  let E := tensorResidueTargetEquiv (WittVector p A) A B (P ⧸ Q)
  have hQ : (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) = LinearMap.ker d := wittCharPFullCoefficientReduction_kernel p A k ρ hρ n hn P Q hIP
  have hk := tensorSurjectiveReduction_kernel (WittVector p A) (WittVector p B) B c (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (P ⧸ Q) d (WittVector.constantCoeff_surjective p) (wittCharPFullCoefficientReduction_surjective p A k ρ hρ n hn P Q hIP) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) hQ
  ext z
  change z ∈ (LinearMap.range (ringHomTensorMap (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))).subtype) ⊔ RingHom.ker (WittVector.constantCoeff : (WittVector p B) →+* B) • (⊤ : Submodule (WittVector p B) (ringHomTensorCarrier (WittVector p A) (WittVector p B) (WittVector.map (p := p) f) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P)))) ↔ E ((tensorSurjectiveReduction (WittVector p A) (WittVector p B) B c (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (P ⧸ Q) d) z) = 0
  rw [E.map_eq_zero_iff]
  change z ∈ LinearMap.range ((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))).subtype.baseChange (WittVector p B)) ⊔ RingHom.ker c.toRingHom • (⊤ : Submodule (WittVector p B) ((WittVector p B) ⊗[(WittVector p A)] (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ↔ (tensorSurjectiveReduction (WittVector p A) (WittVector p B) B c (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (P ⧸ Q) d) z = 0
  rw [hk, LinearMap.mem_ker]
  rfl

end VasiuICM

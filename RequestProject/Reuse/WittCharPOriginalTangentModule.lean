import RequestProject.Reuse.WittCharPRestrictedQuotient
import RequestProject.Reuse.OriginalSubmoduleQuotientFactor
import Mathlib.Algebra.Algebra.Epi
import Mathlib.Algebra.Module.Projective
attribute [local instance] RingHomInvPair.of_ringEquiv
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)

def wittCharPOriginalTangentModule : Module A (P ⧸ Q) := by
  letI := (originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP)
  exact Module.compHom (P ⧸ Q) (wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn).symm.toRingHom

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPOriginalTangentModule_smul :
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  ∀ (r : (wittCharPRestrictedSubring p A k ρ hρ n hn)) (z : (P ⧸ Q)), ((wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) r) • z = r • z := by
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  intro r z
  letI := (originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP)
  change ((wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn).symm ((wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) r)) • z = r • z
  rw [← wittCharPRestrictedQuotientEquiv_mk p A k ρ hρ n hn r, RingEquiv.symm_apply_apply]
  rfl

def wittCharPOriginalTangentTower :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  IsScalarTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (P ⧸ Q) := by
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  refine ⟨fun r a z => ?_⟩
  change (((wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) r) * a) • z = r • (a • z)
  rw [mul_smul, wittCharPOriginalTangentModule_smul p A k ρ hρ n hn P Q hIP]

def wittCharPOriginalTangentQuotientEquiv :
  letI := (originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP);
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  (P ⧸ Q) ≃ₛₗ[RingHomClass.toRingHom (wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn)] (P ⧸ Q) := by
  letI := (originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP)
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  exact { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := fun r z => by
      change r • z = ((wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn).symm ((wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn) r)) • z
      rw [RingEquiv.symm_apply_apply] }

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPOriginalTangentQuotient_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  Module.Projective A (P ⧸ Q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := hproj
  exact Module.Projective.of_ringEquiv (wittCharPRestrictedQuotientEquiv p A k ρ hρ n hn) (wittCharPOriginalTangentQuotientEquiv p A k ρ hρ n hn P Q hIP)

def wittCharPOriginalTangentBaseChangeEquiv :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ≃ₗ[A] (P ⧸ Q) := by
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  letI : Algebra.IsEpi (wittCharPRestrictedSubring p A k ρ hρ n hn) A := Algebra.isEpi_of_surjective_algebraMap (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff_surjective p A k ρ hρ n hn)
  exact TensorProduct.lid' (wittCharPRestrictedSubring p A k ρ hρ n hn) A (P ⧸ Q)

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPOriginalTangentBaseChangeEquiv_tmul :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  ∀ (a : A) (z : (P ⧸ Q)), (wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP) (a ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] z) = a • z := by
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  intro a z
  rfl

include hIP in
omit [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPOriginalTangent_finite :
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  Module.Finite A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  letI : Module.Finite A (P ⧸ Q) := Module.Finite.of_restrictScalars_finite (wittCharPRestrictedSubring p A k ρ hρ n hn) A (P ⧸ Q)
  exact Module.Finite.equiv (wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).symm

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPOriginalTangent_projective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP);
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP);
  Module.Projective A (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := (wittCharPOriginalTangentModule p A k ρ hρ n hn P Q hIP)
  letI := (wittCharPOriginalTangentTower p A k ρ hρ n hn P Q hIP)
  letI : Module.Projective A (P ⧸ Q) := wittCharPOriginalTangentQuotient_projective p A k ρ hρ n hn P Q hIP hproj
  exact Module.Projective.of_equiv (wittCharPOriginalTangentBaseChangeEquiv p A k ρ hρ n hn P Q hIP).symm

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPOriginalTangentModule
#print axioms VasiuICM.wittCharPOriginalTangentModule
#check @VasiuICM.wittCharPOriginalTangentModule_smul
#print axioms VasiuICM.wittCharPOriginalTangentModule_smul
#check @VasiuICM.wittCharPOriginalTangentTower
#print axioms VasiuICM.wittCharPOriginalTangentTower
#check @VasiuICM.wittCharPOriginalTangentQuotientEquiv
#print axioms VasiuICM.wittCharPOriginalTangentQuotientEquiv
#check @VasiuICM.wittCharPOriginalTangentQuotient_projective
#print axioms VasiuICM.wittCharPOriginalTangentQuotient_projective
#check @VasiuICM.wittCharPOriginalTangentBaseChangeEquiv
#print axioms VasiuICM.wittCharPOriginalTangentBaseChangeEquiv
#check @VasiuICM.wittCharPOriginalTangentBaseChangeEquiv_tmul
#print axioms VasiuICM.wittCharPOriginalTangentBaseChangeEquiv_tmul
#check @VasiuICM.wittCharPOriginalTangent_finite
#print axioms VasiuICM.wittCharPOriginalTangent_finite
#check @VasiuICM.wittCharPOriginalTangent_projective
#print axioms VasiuICM.wittCharPOriginalTangent_projective

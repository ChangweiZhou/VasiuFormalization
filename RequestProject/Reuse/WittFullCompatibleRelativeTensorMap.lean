import RequestProject.Reuse.WittRestrictedCoefficientIdealLinear
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uP
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
  (B : Type uB) [CommRing B] (C : Type uC) [CommRing C]
  (g : B →+* C) (a : B →+* A) (b : C →+* A) (hba : b.comp g = a)
include hba in
theorem wittCompatibleRelative_kernel_map_le : Ideal.map g (RingHom.ker a) ≤ RingHom.ker b := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change b (g x) = 0
  change (b.comp g) x = 0
  rw [hba]
  exact hx

variable (f : A →+* B)
def wittFullCompatibleRelativeCoefficientMap :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittRestrictedIdeal p B (RingHom.ker a)) →ₗ[(WittVector p A)] (wittRestrictedIdeal p C (RingHom.ker b)) := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f))
  exact wittRestrictedCoefficientIdealLinearMap p (WittVector p A) B C g (RingHom.ker a) (RingHom.ker b)
    (wittCompatibleRelative_kernel_map_le A B C g a b hba) (WittVector.map (p := p) f) (WittVector.map (p := p) (g.comp f)) (by
      apply RingHom.ext
      intro z
      apply WittVector.ext
      intro i
      rfl)

theorem wittFullCompatibleRelativeCoefficientMap_coe (z : (wittRestrictedIdeal p B (RingHom.ker a))) :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f z : WittVector p C) = WittVector.map g (z : WittVector p B) := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f))
  rfl

variable (P : Type uP) [AddCommGroup P] [Module (WittVector p A) P]

def wittFullCompatibleRelativeTensorMap :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(WittVector p A)] P →ₗ[(WittVector p A)] (wittRestrictedIdeal p C (RingHom.ker b)) ⊗[(WittVector p A)] P := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f))
  exact (wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f).rTensor P

theorem wittFullCompatibleRelativeTensorMap_tmul (z : (wittRestrictedIdeal p B (RingHom.ker a))) (x : P) :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  wittFullCompatibleRelativeTensorMap p A B C g a b hba f P (z ⊗ₜ[(WittVector p A)] x) = (wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f z) ⊗ₜ[(WittVector p A)] x := by
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f)
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f))
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCompatibleRelative_kernel_map_le
#print axioms VasiuICM.wittCompatibleRelative_kernel_map_le
#check @VasiuICM.wittFullCompatibleRelativeCoefficientMap
#print axioms VasiuICM.wittFullCompatibleRelativeCoefficientMap
#check @VasiuICM.wittFullCompatibleRelativeCoefficientMap_coe
#print axioms VasiuICM.wittFullCompatibleRelativeCoefficientMap_coe
#check @VasiuICM.wittFullCompatibleRelativeTensorMap
#print axioms VasiuICM.wittFullCompatibleRelativeTensorMap
#check @VasiuICM.wittFullCompatibleRelativeTensorMap_tmul
#print axioms VasiuICM.wittFullCompatibleRelativeTensorMap_tmul

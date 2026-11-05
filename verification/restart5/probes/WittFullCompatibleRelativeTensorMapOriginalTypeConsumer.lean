import RequestProject.Reuse.WittFullCompatibleRelativeTensorMap
set_option pp.universes true
noncomputable section
namespace VasiuICM
open TensorProduct
universe uA uB uC uP
variable (p : ℕ) [Fact p.Prime] (A : Type uA) [CommRing A]
  (B : Type uB) [CommRing B] (C : Type uC) [CommRing C]
  (g : B →+* C) (a : B →+* A) (b : C →+* A) (hba : b.comp g = a)
include hba in
def consume_wittCompatibleRelative_kernel_map_le : Ideal.map g (RingHom.ker a) ≤ RingHom.ker b := wittCompatibleRelative_kernel_map_le A B C g a b hba

variable (f : A →+* B)
def consume_wittFullCompatibleRelativeCoefficientMap :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittRestrictedIdeal p B (RingHom.ker a)) →ₗ[(WittVector p A)] (wittRestrictedIdeal p C (RingHom.ker b)) := wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f

def consume_wittFullCompatibleRelativeCoefficientMap_coe (z : (wittRestrictedIdeal p B (RingHom.ker a))) :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f z : WittVector p C) = WittVector.map g (z : WittVector p B) := wittFullCompatibleRelativeCoefficientMap_coe p A B C g a b hba f z

variable (P : Type uP) [AddCommGroup P] [Module (WittVector p A) P]

def consume_wittFullCompatibleRelativeTensorMap :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  (wittRestrictedIdeal p B (RingHom.ker a)) ⊗[(WittVector p A)] P →ₗ[(WittVector p A)] (wittRestrictedIdeal p C (RingHom.ker b)) ⊗[(WittVector p A)] P := wittFullCompatibleRelativeTensorMap p A B C g a b hba f P

def consume_wittFullCompatibleRelativeTensorMap_tmul (z : (wittRestrictedIdeal p B (RingHom.ker a))) (x : P) :
  letI := Module.compHom (wittRestrictedIdeal p B (RingHom.ker a)) (WittVector.map (p := p) f);
  letI := Module.compHom (wittRestrictedIdeal p C (RingHom.ker b)) (WittVector.map (p := p) (g.comp f));
  wittFullCompatibleRelativeTensorMap p A B C g a b hba f P (z ⊗ₜ[(WittVector p A)] x) = (wittFullCompatibleRelativeCoefficientMap p A B C g a b hba f z) ⊗ₜ[(WittVector p A)] x := wittFullCompatibleRelativeTensorMap_tmul p A B C g a b hba f P z x
end VasiuICM

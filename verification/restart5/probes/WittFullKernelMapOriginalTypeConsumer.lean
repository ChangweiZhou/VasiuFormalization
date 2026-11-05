import RequestProject.Reuse.WittFullKernelMap
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uB uC
variable (p : ℕ) [Fact p.Prime] (B : Type uB) [CommRing B]
  (C : Type uC) [CommRing C] (g : B →+* C)
def consume_wittFullKernelMap : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) →ₛₗ[(WittVector.map (p := p) g)] (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) := wittFullKernelMap p B C g

def consume_wittFullKernelMap_coe (z : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B))) :
    (wittFullKernelMap p B C g z : WittVector p C) = (WittVector.map (p := p) g) (z : WittVector p B) := wittFullKernelMap_coe p B C g z

def consume_wittFullKernelMap_divided (z : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B))) :
    (WittVector.map (p := p) g) (wittKernelDividedFrobenius p B z) =
      wittKernelDividedFrobenius p C (wittFullKernelMap p B C g z) := wittFullKernelMap_divided p B C g z

def consume_wittFullKernelMap_frobenius [CharP B p] [CharP C p] (z : WittVector p B) :
    (WittVector.map (p := p) g) (WittVector.frobenius z) = WittVector.frobenius ((WittVector.map (p := p) g) z) := wittFullKernelMap_frobenius p B C g z

end VasiuICM

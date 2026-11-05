import RequestProject.Reuse.WittKernelDividedFrobenius
noncomputable section
namespace VasiuICM
universe uB uC
variable (p : ℕ) [Fact p.Prime] (B : Type uB) [CommRing B]
  (C : Type uC) [CommRing C] (g : B →+* C)
def wittFullKernelMap : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B)) →ₛₗ[(WittVector.map (p := p) g)] (RingHom.ker (WittVector.constantCoeff : WittVector p C →+* C)) where
  toFun z := ⟨(WittVector.map (p := p) g) z, by
    change g ((z : WittVector p B).coeff 0) = 0
    rw [show (z : WittVector p B).coeff 0 = 0 from z.property, map_zero]⟩
  map_add' z w := by apply Subtype.ext; exact map_add (WittVector.map (p := p) g) _ _
  map_smul' a z := by apply Subtype.ext; exact map_mul (WittVector.map (p := p) g) _ _

theorem wittFullKernelMap_coe (z : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B))) :
    (wittFullKernelMap p B C g z : WittVector p C) = (WittVector.map (p := p) g) (z : WittVector p B) := by
  rfl

theorem wittFullKernelMap_divided (z : (RingHom.ker (WittVector.constantCoeff : WittVector p B →+* B))) :
    (WittVector.map (p := p) g) (wittKernelDividedFrobenius p B z) =
      wittKernelDividedFrobenius p C (wittFullKernelMap p B C g z) := by
  apply WittVector.ext
  intro i
  rfl

theorem wittFullKernelMap_frobenius [CharP B p] [CharP C p] (z : WittVector p B) :
    (WittVector.map (p := p) g) (WittVector.frobenius z) = WittVector.frobenius ((WittVector.map (p := p) g) z) := by
  apply WittVector.ext
  intro i
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius_charP, map_pow]
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittFullKernelMap
#print axioms VasiuICM.wittFullKernelMap
#check @VasiuICM.wittFullKernelMap_coe
#print axioms VasiuICM.wittFullKernelMap_coe
#check @VasiuICM.wittFullKernelMap_divided
#print axioms VasiuICM.wittFullKernelMap_divided
#check @VasiuICM.wittFullKernelMap_frobenius
#print axioms VasiuICM.wittFullKernelMap_frobenius

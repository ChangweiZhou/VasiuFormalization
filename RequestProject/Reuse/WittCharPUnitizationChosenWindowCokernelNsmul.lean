import RequestProject.Reuse.WittCharPUnitizationChosenWindowCokernelMap
import RequestProject.Reuse.WittCharPUnitizationRelativeWindowCokernelNsmul
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uP uP2
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance WittCharPUnitizationChosenWindowCokernelNsmulCharX : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (P2 : Type uP2) [AddCommGroup P2] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P2] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  (Q2 : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) (hIP2 : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) ≤ Q2)
  (D2 : Q2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2) (F2 : P2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2)
  (hact2 : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P2) (q : Q2), (q:P2) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D2 q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F2 v)
  (hD2 : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D2) = ⊤)


variable (a b : P →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P2)
  (ha : ∀ q : Q, a (q:P) ∈ Q2)
  (haF : ∀ x, a (F x) = F2 (a x))
  (haD : ∀ q : Q, a (D q) = D2 ⟨a (q:P), ha q⟩)
  (hb : ∀ q : Q, b (q:P) ∈ Q2)
  (hbF : ∀ x, b (F x) = F2 (b x))
  (hbD : ∀ q : Q, b (D q) = D2 ⟨b (q:P), hb q⟩)
  (r : ℕ) (hab : b = r • a)
include hact hD hact2 hD2 haF haD hbF hbD hab in
theorem wittCharPUnitizationChosenWindowCokernelMap_nsmul_of_eq :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 b hb hbF hbD hproj hproj2) = r • (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  exact wittCharPUnitizationRelativeWindowCokernelMap_nsmul_of_eq p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a b ha haF haD hb hbF hbD r hab hproj hproj2

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationChosenWindowCokernelMap_nsmul_of_eq
#print axioms VasiuICM.wittCharPUnitizationChosenWindowCokernelMap_nsmul_of_eq

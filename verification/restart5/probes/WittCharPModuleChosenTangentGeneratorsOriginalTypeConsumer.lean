import RequestProject.Reuse.WittCharPModuleChosenTangentGenerators
set_option pp.universes true
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
universe uA uk uM uN uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (M : Type uM) [AddCommGroup M] [Module A M]
local instance charMChosenTangentGeneratorsConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

include hact hD in
def consume_wittCharPModuleChosenTangentGenerator :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*(Classical.choose (squareZeroModuleNilObject A M).nilpotent)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n (Classical.choose (squareZeroModuleNilObject A M).nilpotent) hn (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*(Classical.choose (squareZeroModuleNilObject A M).nilpotent)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n (Classical.choose (squareZeroModuleNilObject A M).nilpotent) hn (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  M → P → (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj) := wittCharPModuleChosenTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleChosenTangentEquiv_generator :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*(Classical.choose (squareZeroModuleNilObject A M).nilpotent)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n (Classical.choose (squareZeroModuleNilObject A M).nilpotent) hn (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*(Classical.choose (squareZeroModuleNilObject A M).nilpotent)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n (Classical.choose (squareZeroModuleNilObject A M).nilpotent) hn (Classical.choose_spec (squareZeroModuleNilObject A M).nilpotent)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  ∀ (m : M) (u : P), wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj (wittCharPModuleChosenTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M hproj m u) = wittCharPModuleTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M hproj m u := wittCharPModuleChosenTangentEquiv_generator p A k ρ hρ n hn P Q hIP D F hact hD M
end VasiuICM

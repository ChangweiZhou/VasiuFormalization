import RequestProject.Reuse.WittCharPModuleTangentObject
set_option pp.universes true
noncomputable section
open TensorProduct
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
local instance charMFixedTangentConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p

include hact hD in
abbrev consume_wittCharPModuleTangent :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  Type (max uA uM uP) := wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
def consume_wittCharPModuleTangentGenerator :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  M → P → wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj := wittCharPModuleTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
def consume_wittCharPModuleTangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj ≃+ M ⊗[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) := wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M

include hact hD in
theorem consume_wittCharPModuleTangentEquiv_generator :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  ∀ (m : M) (u : P), wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj (wittCharPModuleTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M hproj m u) = m ⊗ₜ[A] ((1 : A) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (Submodule.Quotient.mk u : P ⧸ Q)) := wittCharPModuleTangentEquiv_generator p A k ρ hρ n hn P Q hIP D F hact hD M
end VasiuICM

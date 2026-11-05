import RequestProject.Reuse.WittCharPModuleTangentMaps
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
local instance charMFixedTangentMapsConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier M)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier M) p
variable (N : Type uN) [AddCommGroup N] [Module A N] (f : M →ₗ[A] N)
local instance charNFixedTangentMapsConsumer : CharP (Unitization A (VasiuSquareZeroModule.Carrier N)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier N) p

include hact hD in
def consume_wittCharPModuleTangentMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier N)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier N)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier N)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier N)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier N)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier N) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier N) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier N);
  wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj →+ wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD N hproj := wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f

include hact hD in
theorem consume_wittCharPModuleTangentMap_generator :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier N)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier N)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier N)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier N)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier N)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier N) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier N) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier N);
  ∀ (m : M) (u : P), wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj (wittCharPModuleTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD M hproj m u) = wittCharPModuleTangentGenerator p A k ρ hρ n hn P Q hIP D F hact hD N hproj (f m) u := wittCharPModuleTangentMap_generator p A k ρ hρ n hn P Q hIP D F hact hD M N f

include hact hD in
theorem consume_wittCharPModuleTangentEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier M)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier M)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier M)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier M)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier M) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier M) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier M) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A M)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier M)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier M) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier M) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier M);
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A (VasiuSquareZeroModule.Carrier N)) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier N)))) (((wittCharPRestrictedSubring p (Unitization A (VasiuSquareZeroModule.Carrier N)) k (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) (n*2) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A (VasiuSquareZeroModule.Carrier N)) k ρ hρ (VasiuNilpotentSplitTest.residue A (VasiuSquareZeroModule.Carrier N) ρ) (VasiuNilpotentSplitTest.residue_surjective A (VasiuSquareZeroModule.Carrier N) ρ hρ) n (n*2) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A (VasiuSquareZeroModule.Carrier N) ρ n 2 hn (VasiuSquareZeroModule.augmentation_square_zero A N)) (VasiuNilpotentSplitTest.sectionMap A (VasiuSquareZeroModule.Carrier N)) (RingHom.id k) (unitization_section_residue A k (VasiuSquareZeroModule.Carrier N) ρ)));
  letI := Module.compHom (VasiuSquareZeroModule.Carrier N) (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := ringHomCompModuleTower (wittCharPRestrictedSubring p A k ρ hρ n hn) A (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) (VasiuSquareZeroModule.Carrier N);
  ∀ z : wittCharPModuleTangent p A k ρ hρ n hn P Q hIP D F hact hD M hproj, wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD N hproj (wittCharPModuleTangentMap p A k ρ hρ n hn P Q hIP D F hact hD M N f hproj z) = TensorProduct.map f (LinearMap.id : (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) →ₗ[A] (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD M hproj z) := wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD M N f
end VasiuICM

import RequestProject.Reuse.WittCharPUnitizationSquareZeroTangent
import RequestProject.Reuse.WittCharPUnitizationRelativeCokernelMaps
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (d : ℕ) (hd : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXTangentNaturality : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (h2 : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^2 = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (h2Y : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^2 = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYTangentNaturality : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

def wittCharPUnitizationTangentCoefficientMap :
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  X →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] Y := by
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  exact { toFun := φ, map_add' := φ.map_add, map_smul' := fun r a => φ.map_smul ((wittCharPRestrictedConstantCoeff p A k ρ hρ n hn) r) a }

omit [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P] in
theorem wittCharPUnitizationRelativeTensorMap_pureHead :
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  ∀ (a : X) (u : P), (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P Y e he φ) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u) = (wittCharPUnitizationPureHead p A Y (φ a)) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u := by
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  intro a u
  rw [wittCharPUnitizationRelativeTensorMap_tmul]
  congr 1
  apply Subtype.ext
  change WittVector.map (VasiuNilpotentSplitTest.map A X Y φ) (WittVector.teichmuller p (a : (Unitization A X))) = WittVector.teichmuller p ((φ a) : (Unitization A Y))
  rw [WittVector.map_teichmuller, VasiuNilpotentSplitTest.map_inr]

include hact hD in
theorem wittCharPUnitizationSquareZeroTangentEquiv_map_pureHead :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  ∀ (a : X) (u : P), (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj) ((wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj) ((wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u))) = (φ a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (Submodule.Quotient.mk u : P ⧸ Q) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  intro a u
  have hm := wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u)
  have ht := wittCharPUnitizationRelativeTensorMap_pureHead p A k ρ hρ n hn X d hd P Y e he φ a u
  have hy := wittCharPUnitizationSquareZeroTangentEquiv_pureHead p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj (φ a) u
  exact (congrArg (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj) hm).trans ((congrArg (fun w => (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj) ((wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn Y e he P Q hIP D F hact hD hproj) w)) ht).trans hy)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationTangentCoefficientMap
#print axioms VasiuICM.wittCharPUnitizationTangentCoefficientMap
#check @VasiuICM.wittCharPUnitizationRelativeTensorMap_pureHead
#print axioms VasiuICM.wittCharPUnitizationRelativeTensorMap_pureHead
#check @VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_map_pureHead
#print axioms VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_map_pureHead

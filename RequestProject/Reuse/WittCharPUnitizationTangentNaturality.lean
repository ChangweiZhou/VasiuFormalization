import RequestProject.Reuse.TensorQuotientAddEquivExt
import RequestProject.Reuse.WittCharPUnitizationTangentGenerators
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
local instance charXTangentNaturalityFinal : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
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
local instance charYTangentNaturalityFinal : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p

include hact hD in
theorem wittCharPUnitizationSquareZeroTangentEquiv_natural :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn);
  ∀ z : (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj), (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj) ((wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj) z) = (TensorProduct.map (wittCharPUnitizationTangentCoefficientMap p A k ρ hρ n hn X Y φ) (LinearMap.id : (P ⧸ Q) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) ((wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj) z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  letI := Module.compHom X (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  letI := Module.compHom Y (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)
  let f := (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn Y e he h2Y P Q hIP D F hact hD hproj).toAddMonoidHom.comp (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he φ hproj)
  let g := (TensorProduct.map (wittCharPUnitizationTangentCoefficientMap p A k ρ hρ n hn X Y φ) (LinearMap.id : (P ⧸ Q) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))).toAddMonoidHom.comp (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj).toAddMonoidHom
  exact tensorQuotientAddEquiv_ext (wittCharPRestrictedSubring p A k ρ hρ n hn) X P Q (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) (Y ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) (wittCharPUnitizationSquareZeroTangentEquiv p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj)
    (fun a u => (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ((wittCharPUnitizationPureHead p A X a) ⊗ₜ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] u))
    (wittCharPUnitizationSquareZeroTangentEquiv_pureHead p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj) f g (by
      intro a u
      have hp := wittCharPUnitizationSquareZeroTangentEquiv_map_pureHead p A k ρ hρ n hn X d hd P Q hIP D F hact hD Y e he h2Y φ hproj a u
      have hs := wittCharPUnitizationSquareZeroTangentEquiv_pureHead p A k ρ hρ n hn X d hd h2 P Q hIP D F hact hD hproj a u
      exact hp.trans (congrArg (TensorProduct.map (wittCharPUnitizationTangentCoefficientMap p A k ρ hρ n hn X Y φ) (LinearMap.id : (P ⧸ Q) →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q))) hs).symm)

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_natural
#print axioms VasiuICM.wittCharPUnitizationSquareZeroTangentEquiv_natural

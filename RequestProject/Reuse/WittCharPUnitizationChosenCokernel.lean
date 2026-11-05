import RequestProject.Reuse.WittCharPUnitizationCokernelGeneratorIdentity
import RequestProject.Reuse.WittCharPUnitizationCokernelGeneratorComposition
noncomputable section
open TensorProduct
namespace VasiuICM
universe uA uk uX uY uZ uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : Type uX) [NonUnitalCommRing X] [Module A X]
  [IsScalarTower A X X] [SMulCommClass A X X]
  (hNX : ∃ d : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^d = ⊥)
local instance charXChosenCokernel : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (Y : Type uY) [NonUnitalCommRing Y] [Module A Y]
  [IsScalarTower A Y Y] [SMulCommClass A Y Y]
  (hNY : ∃ e : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))^e = ⊥)
  (φ : X →ₙₐ[A] Y)
local instance charYChosenCokernel : CharP (Unitization A Y) p := VasiuNilpotentSplitTest.characteristic A Y p
variable (Z : Type uZ) [NonUnitalCommRing Z] [Module A Z]
  [IsScalarTower A Z Z] [SMulCommClass A Z Z]
  (hNZ : ∃ j : ℕ, (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Z))^j = ⊥)
  (ψ : Y →ₙₐ[A] Z)
local instance charZChosenCokernel : CharP (Unitization A Z) p := VasiuNilpotentSplitTest.characteristic A Z p

include hact hD in
abbrev wittCharPUnitizationChosenCokernel :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  Type (max uA uX uP) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD hproj)

include hact hD in
def wittCharPUnitizationChosenCokernelMk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) →+ (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  exact (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD hproj)

include hact hD in
def wittCharPUnitizationChosenCokernelMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj) →+ (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD Y (Classical.choose hNY) (Classical.choose_spec hNY) φ hproj)

include hact hD in
theorem wittCharPUnitizationChosenCokernelMap_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)));
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*(Classical.choose hNY)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n (Classical.choose hNY) hn (Classical.choose_spec hNY))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*(Classical.choose hNY)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n (Classical.choose hNY) hn (Classical.choose_spec hNY)) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)));
  let CX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let CY := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  let actual : CX → CY := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj);
  let mkX : ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) → CX := (wittCharPUnitizationChosenCokernelMk p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let mkY : ((wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P) → CY := (wittCharPUnitizationChosenCokernelMk p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  ∀ x, actual (mkX x) = mkY ((wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Y (Classical.choose hNY) (Classical.choose_spec hNY) φ) x) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*(Classical.choose hNX)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*(Classical.choose hNX)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n (Classical.choose hNX) hn (Classical.choose_spec hNX)) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ)))
  letI := Module.compHom (wittRestrictedIdeal p (Unitization A Y) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A Y))) (((wittCharPRestrictedSubring p (Unitization A Y) k (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) (n*(Classical.choose hNY)) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n (Classical.choose hNY) hn (Classical.choose_spec hNY))).subtype).comp (wittCharPRestrictedMap p A k (Unitization A Y) k ρ hρ (VasiuNilpotentSplitTest.residue A Y ρ) (VasiuNilpotentSplitTest.residue_surjective A Y ρ hρ) n (n*(Classical.choose hNY)) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A Y ρ n (Classical.choose hNY) hn (Classical.choose_spec hNY)) (VasiuNilpotentSplitTest.sectionMap A Y) (RingHom.id k) (unitization_section_residue A k Y ρ)))
  intro CX CY actual mkX mkY x
  exact wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD Y (Classical.choose hNY) (Classical.choose_spec hNY) φ hproj x

include hact hD in
theorem wittCharPUnitizationChosenCokernelMap_id :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let actual : CX → CX := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD X hNX (NonUnitalAlgHom.id A X) hproj);
  ∀ x, actual x = x := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CX actual
  exact wittCharPUnitizationRelativeCokernelMap_id p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD hproj

include hact hD in
theorem wittCharPUnitizationChosenCokernelMap_comp :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CX := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X hNX P Q hIP D F hact hD hproj);
  let CY := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Y hNY P Q hIP D F hact hD hproj);
  let CZ := (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Z hNZ P Q hIP D F hact hD hproj);
  let first : CX → CY := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Y hNY φ hproj);
  let second : CY → CZ := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Y hNY P Q hIP D F hact hD Z hNZ ψ hproj);
  let direct : CX → CZ := (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X hNX P Q hIP D F hact hD Z hNZ (ψ.comp φ) hproj);
  ∀ x, second (first x) = direct x := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CX CY CZ first second direct
  exact wittCharPUnitizationRelativeCokernelMap_comp p A k ρ hρ n hn X (Classical.choose hNX) (Classical.choose_spec hNX) P Q hIP D F hact hD Y (Classical.choose hNY) (Classical.choose_spec hNY) φ Z (Classical.choose hNZ) (Classical.choose_spec hNZ) ψ hproj

end VasiuICM

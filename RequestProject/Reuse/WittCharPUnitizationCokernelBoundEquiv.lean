import RequestProject.Reuse.WittCharPUnitizationCokernelBoundRoundTrip
import RequestProject.Reuse.WittCharPUnitizationCokernelGeneratorIdentity
import RequestProject.Reuse.WittCharPUnitizationCokernelGeneratorComposition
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
local instance charXBoundChange : CharP (Unitization A X) p := VasiuNilpotentSplitTest.characteristic A X p
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)


variable (e : ℕ) (he : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^e = ⊥)
  (t : ℕ) (ht : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))^t = ⊥)

include hact hD in
def wittCharPUnitizationCokernelBoundEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) ≃+ (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  let forward : (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) →+ (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj) := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD X e he (NonUnitalAlgHom.id A X) hproj)
  let backward : (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj) →+ (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj) := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X e he P Q hIP D F hact hD X d hd (NonUnitalAlgHom.id A X) hproj)
  exact forward.toAddEquiv backward
    (AddMonoidHom.ext (wittCharPUnitizationCokernelBound_roundTrip p A k ρ hρ n hn X d hd P Q hIP D F hact hD e he hproj))
    (AddMonoidHom.ext (wittCharPUnitizationCokernelBound_roundTrip p A k ρ hρ n hn X e he P Q hIP D F hact hD d hd hproj))

include hact hD in
theorem wittCharPUnitizationCokernelBoundEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CD := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CE := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj);
  let equiv : CD → CE := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD e he hproj);
  let actual : CD → CE := (wittCharPUnitizationRelativeCokernelMap p A k ρ hρ n hn X d hd P Q hIP D F hact hD X e he (NonUnitalAlgHom.id A X) hproj);
  ∀ q, equiv q = actual q := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CD CE equiv actual q
  rfl

include hact hD in
theorem wittCharPUnitizationCokernelBoundEquiv_mk :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let TD := (letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*d) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*d) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n d hn hd) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ))); ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P));
  let TE := (letI := Module.compHom (wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) (((wittCharPRestrictedSubring p (Unitization A X) k (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) (n*e) (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n e hn he)).subtype).comp (wittCharPRestrictedMap p A k (Unitization A X) k ρ hρ (VasiuNilpotentSplitTest.residue A X ρ) (VasiuNilpotentSplitTest.residue_surjective A X ρ hρ) n (n*e) hn (VasiuNilpotentSplitTest.residue_kernel_pow_eq_bot A X ρ n e hn he) (VasiuNilpotentSplitTest.sectionMap A X) (RingHom.id k) (unitization_section_residue A k X ρ))); ((wittRestrictedIdeal p (Unitization A X) (RingHom.ker (VasiuNilpotentSplitTest.augmentation A X))) ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P));
  let CD := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CE := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj);
  let equiv : CD → CE := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD e he hproj);
  let mkD : TD → CD := (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let mkE : TE → CE := (wittCharPUnitizationRelativeCokernelMk p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj);
  let tensor : TD → TE := (wittCharPUnitizationRelativeTensorMap p A k ρ hρ n hn X d hd P X e he (NonUnitalAlgHom.id A X));
  ∀ x, equiv (mkD x) = mkE (tensor x) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj TD TE CD CE equiv mkD mkE tensor x
  exact wittCharPUnitizationRelativeCokernelMap_mk p A k ρ hρ n hn X d hd P Q hIP D F hact hD X e he (NonUnitalAlgHom.id A X) hproj x

include hact hD in
theorem wittCharPUnitizationCokernelBoundEquiv_refl :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CD := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let equiv : CD → CD := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD d hd hproj);
  ∀ q, equiv q = q := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CD equiv
  exact wittCharPUnitizationRelativeCokernelMap_id p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj

include hact hD in
theorem wittCharPUnitizationCokernelBoundEquiv_trans :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let CD := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X d hd P Q hIP D F hact hD hproj);
  let CE := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X e he P Q hIP D F hact hD hproj);
  let CT := (wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn X t ht P Q hIP D F hact hD hproj);
  let first : CD → CE := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD e he hproj);
  let second : CE → CT := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X e he P Q hIP D F hact hD t ht hproj);
  let direct : CD → CT := (wittCharPUnitizationCokernelBoundEquiv p A k ρ hρ n hn X d hd P Q hIP D F hact hD t ht hproj);
  ∀ q, second (first q) = direct q := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj CD CE CT first second direct
  exact wittCharPUnitizationRelativeCokernelMap_comp p A k ρ hρ n hn X d hd P Q hIP D F hact hD X e he (NonUnitalAlgHom.id A X) X t ht (NonUnitalAlgHom.id A X) hproj

end VasiuICM

import RequestProject.Reuse.WittCharPRestrictedFrobeniusWindowIterationIdentification
import RequestProject.Reuse.WittCharPOriginalRestrictedVerschiebungPRange
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
  (X : (WeakFrameWindow.{uA,max uA uP} (wittCharPRestrictedSubring p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)))
theorem wittCharPRestrictedFrobeniusWindow_optional_exists_ideal_range :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  wittCharPOriginalRestrictedOptionalNilpotent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective →
    ∃ m : ℕ, 0 < m ∧ LinearMap.range (((wittCharPRestrictedFrobeniusWindowNatTransIterate p A k ρ hρ n hn m).app X).toLinearMap) ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) X.hodge X.ideal_hodge
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) X
  intro hnil
  obtain ⟨m, hm, hpm⟩ := wittCharPOriginalRestrictedOptionalNilpotent_exists_p_range p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective hnil
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) m) X
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) m) X
  have hpI : (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn))) ≤ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (wittCharPRestricted_p_mem_constantKernel p A k ρ hρ n hn)
  have hback : ∀ z : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) m) X), z ∈ (Ideal.span ({(p : (wittCharPRestrictedSubring p A k ρ hρ n hn))} : Set (wittCharPRestrictedSubring p A k ρ hρ n hn))) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (twistedCoefficientPower (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) m) X)) →
      (wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X m).symm z ∈ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) ((wittCharPRestrictedFrobeniusWindowFunctorIterate p A k ρ hρ n hn m).obj X)) := by
    intro z hz
    refine Submodule.smul_induction_on hz ?_ ?_
    · intro r hr u _
      rw [(wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X m).symm.map_smul]
      exact Submodule.smul_mem_smul (hpI hr) Submodule.mem_top
    · intro u v hu hv
      rw [(wittCharPRestrictedFrobeniusWindowIterationCarrierEquiv p A k ρ hρ n hn X m).symm.map_add]
      exact Submodule.add_mem _ hu hv
  refine ⟨m, hm, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx := hback _ (hpm ⟨x,rfl⟩)
  rw [← wittCharPRestrictedFrobeniusWindowNatTransIterate_carrier p A k ρ hρ n hn X m x] at hx
  simpa only [LinearEquiv.symm_apply_apply] using! hx
end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_ideal_range
#print axioms VasiuICM.wittCharPRestrictedFrobeniusWindow_optional_exists_ideal_range

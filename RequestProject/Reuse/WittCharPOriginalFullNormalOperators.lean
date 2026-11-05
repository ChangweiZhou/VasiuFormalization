import RequestProject.Reuse.WittCharPOriginalFullWittCanonical
import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
noncomputable section
namespace VasiuICM
universe uA uK uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uK) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

include hact hD in
theorem wittCharPOriginalFullWittOperators_exists_normalCoordinates :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
    ∃ (r s : ℕ) (c : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) ≃ₗ[(WittVector p A)] ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A))))
      (cQ : ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ≃ₗ[(WittVector p A)] (LinearMap.range (idealNormalInclusion (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s)))) (U : ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A))) ≃ₗ[(WittVector p A)] ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A)))),
      (∀ q : ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))), (cQ q : ((Fin r → (WittVector p A)) × (Fin s → (WittVector p A)))) = c (q : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) ∧
      (∀ x : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P), c ((wittCharPOriginalFullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj).1 x) = idealNormalFrobenius (WittVector p A) (WittVector.frobenius (p := p) (R := A)) (p : (WittVector p A)) (Fin r) (Fin s) U (c x)) ∧
      (∀ q : ↥(LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔ (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))), c ((wittCharPOriginalFullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj).2 q) = idealNormalSubmoduleDivided (WittVector p A) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A) (Fin r) (Fin s) U (cQ q)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P
  obtain ⟨r,s,e,hc,U,heD,heF⟩ :=
    wittCharPOriginal_exists_normalOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj
  have hIJ : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) := by
    intro a ha
    exact ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) ⟨a,ha⟩).property
  let FT := normalOriginalSourceTensorFrobenius (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (Fin r) (Fin s) P e (WittVector.frobenius (p := p) (R := A)) (p:(WittVector p A)) U
  let DT := normalTensorEnlargedDivided (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A) U
  have hi : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) a : (WittVector p A)) = (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) := fun _ => rfl
  have hσ : ∀ a : (wittCharPRestrictedSubring p A k ρ hρ n hn), (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) a) = (WittVector.frobenius (p := p) (R := A)) ((wittCharPFullCoefficientInclusion p A k ρ hρ n hn) a) :=
    wittCharPFullCoefficient_frobenius p A k ρ hρ n hn
  have hδ : ∀ a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a) = (wittKernelDividedFrobenius p A) ((wittCharPRestrictedKernelToFull p A k ρ hρ n hn) a) :=
    wittCharPFullCoefficient_divided p A k ρ hρ n hn
  have hs :
      (∀ v : P, FT (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 (F v)) ∧
      (∀ q : Q, DT (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) P Q q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P 1 (D q)) ∧
      (∀ (a : (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A))) (v : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) (q : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) Q P Q.subtype) ⊔
      (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) • (⊤ : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))) : Submodule (WittVector p A) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P))),
        (q : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) P) = (a:(WittVector p A)) • v → DT q = (wittKernelDividedFrobenius p A) a • FT v) ∧
      Submodule.span (WittVector p A) (Set.range DT) = ⊤ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      exact normalTensorArbitraryFrobenius_tmul_one (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (Fin r) (Fin s) P e
        (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (WittVector.frobenius (p := p) (R := A)) (p:(wittCharPRestrictedSubring p A k ρ hρ n hn)) (p:(WittVector p A)) U hσ (map_natCast (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) p) F heF v
    · intro q
      exact normalTensorEnlargedDivided_generator (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ
        (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (WittVector.frobenius (p := p) (R := A)) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) (wittKernelDividedFrobenius p A) U (wittCharPRestrictedKernelToFull p A k ρ hρ n hn) hi hσ hδ D heD q
    · exact normalTensorEnlargedOperators_ideal_action (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ
        (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A) (p:(WittVector p A)) U (wittFullKernelDivided_relation p A)
    · exact normalTensorEnlargedDivided_span (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ (WittVector.frobenius (p := p) (R := A)) (wittKernelDividedFrobenius p A) U
        (wittFullKernelVElement p A 1)
        (wittFullKernelDivided_VElement p A 1)
  have heq : (FT, DT) = (wittCharPOriginalFullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj) :=
    (wittCharPOriginal_existsUnique_fullWittOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj).unique hs
      (wittCharPOriginalFullWittOperators_spec p A k ρ hρ n hn P Q hIP D F hact hD hproj).1
  let c := normalOriginalSourceBaseChange (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (Fin r) (Fin s) P e
  let cQ := normalTensorEnlargedHodgeEquiv (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ
  let Ufull := finiteCoordinateAutomorphismReduction (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (Fin r) (Fin s) U
  refine ⟨r, s, c, cQ, Ufull, ?_, ?_, ?_⟩
  · intro q
    exact normalTensorEnlargedHodgeEquiv_coe (wittCharPRestrictedSubring p A k ρ hρ n hn) (WittVector p A) (wittCharPFullCoefficientInclusion p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (WittVector.constantCoeff : (WittVector p A) →+* A)) (Fin r) (Fin s) P Q e hc hIJ q
  · intro x
    rw [← congrArg Prod.fst heq]
    simp only [FT, normalOriginalSourceTensorFrobenius, c, Ufull,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  · intro q
    rw [← congrArg Prod.snd heq]
    simp only [DT, normalTensorEnlargedDivided, c, cQ, Ufull,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
end VasiuICM

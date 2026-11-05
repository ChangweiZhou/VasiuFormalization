import RequestProject.Reuse.WittCharPOriginalNormalOperators
import RequestProject.Reuse.WittCharPRestrictedFrobeniusTestMap
import RequestProject.Reuse.NormalTensorEnlargedOperatorSquares
import RequestProject.Reuse.NormalTensorEnlargedSemilinearExt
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
theorem wittCharPOriginal_existsUnique_restrictedFrobeniusOperators :
    letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
    Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q) →
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
    letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
    letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
    ∃! op : (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) × (↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔
      (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))
      →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P),
      (∀ v : P, op.1 (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 (F v)) ∧
      (∀ q : Q, op.2 (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) P Q q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 (D q)) ∧
      (∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (q : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔
      (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))),
        (q : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → op.2 q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • op.1 v) ∧
      Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range op.2) = ⊤ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorAddCommGroup (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q
  letI := ringHomTensorTargetModule (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P
  obtain ⟨r,s,e,hc,U,heD,heF⟩ :=
    wittCharPOriginal_exists_normalOperators p A k ρ hρ n hn P Q hIP D F hact hD hproj
  have hIJ : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) ≤ Ideal.comap (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) := by
    intro z hz
    have hm := ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) ⟨z,hz⟩).property
    rwa [wittCharPRestrictedFrobeniusIdealMap_coe] at hm
  let FT := normalOriginalSourceTensorFrobenius (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) P e (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (p:(wittCharPRestrictedSubring p A k ρ hρ n hn)) U
  let DT := normalTensorEnlargedDivided (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) P Q e hc hIJ (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) U
  have hi : ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (z : (wittCharPRestrictedSubring p A k ρ hρ n hn)) :=
    wittCharPRestrictedFrobeniusIdealMap_coe p A k ρ hρ n hn
  have hσ : ∀ z : (wittCharPRestrictedSubring p A k ρ hρ n hn), (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) z) = (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedFrobenius p A k ρ hρ n hn) z) := fun _ => rfl
  have hδ : ∀ z : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)), (wittCharPRestrictedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) z) = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) ((wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) z) :=
    wittCharPRestrictedFrobenius_divided p A k ρ hρ n hn
  have hs :
      (∀ v : P, FT (ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 v) = ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 (F v)) ∧
      (∀ q : Q, DT (normalTensorEnlargedHodgeGenerator (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) P Q q) =
        ringHomTensorTmul (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P 1 (D q)) ∧
      (∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) (q : ↥((LinearMap.range (ringHomTensorMap (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) Q P Q.subtype) ⊔
      (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))) : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) (ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P))),
        (q : ringHomTensorCarrier (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → DT q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • FT v) ∧
      Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range DT) = ⊤ := by
    refine ⟨?_,?_,?_,?_⟩
    · intro v
      exact normalTensorArbitraryFrobenius_tmul_one (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (Fin r) (Fin s) P e
        (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (p:(wittCharPRestrictedSubring p A k ρ hρ n hn)) (p:(wittCharPRestrictedSubring p A k ρ hρ n hn)) U hσ (map_natCast (wittCharPRestrictedFrobenius p A k ρ hρ n hn) p) F heF v
    · intro q
      exact normalTensorEnlargedDivided_generator (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) P Q e hc hIJ
        (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) U (wittCharPRestrictedIdealMap p A k A k ρ hρ ρ hρ n n hn hn (_root_.frobenius A p) (_root_.frobenius k p) (wittCharPFrobenius_residue_square p A k ρ)) hi hσ hδ D heD q
    · exact normalTensorEnlargedOperators_ideal_action (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) P Q e hc hIJ
        (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) (p:(wittCharPRestrictedSubring p A k ρ hρ n hn)) U (wittCharPRestrictedDividedFrobenius_relation p A k ρ hρ n hn)
    · exact normalTensorEnlargedDivided_span (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) (Fin r) (Fin s) P Q e hc hIJ (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) U
        (wittCharPRestrictedVElement p A k ρ hρ n hn 1)
        (wittCharPRestrictedDividedFrobenius_VElement p A k ρ hρ n hn 1)
  refine ⟨(FT,DT), hs, ?_⟩
  intro op hop
  have he := normalTensorEnlargedOperators_unique (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedSubring p A k ρ hρ n hn) (wittCharPRestrictedFrobenius p A k ρ hρ n hn) (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) P Q (wittCharPRestrictedFrobenius p A k ρ hρ n hn) op.1 FT op.2 DT (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn)
    (fun v => (hop.1 v).trans (hs.1 v).symm)
    (fun q => (hop.2.1 q).trans (hs.2.1 q).symm)
    hop.2.2.1 hs.2.2.1
  exact Prod.ext he.1 he.2
end VasiuICM

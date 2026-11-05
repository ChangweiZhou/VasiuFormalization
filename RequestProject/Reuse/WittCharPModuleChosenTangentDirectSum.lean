import RequestProject.Reuse.TensorTargetCanonicalDirectSum
import RequestProject.Reuse.WittCharPModuleChosenTangentTensorEquiv
noncomputable section
open TensorProduct DirectSum
namespace VasiuICM
universe uA uk uM uN uP uI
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


variable (ι : Type uI) [DecidableEq ι] (M : ι → Type uM)
  [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

include hact hD in
def wittCharPModuleChosenTangentDirectSumMap :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (⨁ i, wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) →+ (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact DirectSum.toAddMonoid (fun i => wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj)

include hact hD in
theorem wittCharPModuleChosenTangentDirectSumMap_summand :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  ∀ (i : ι) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj), wittCharPModuleChosenTangentDirectSumMap p A k ρ hρ n hn P Q hIP D F hact hD ι M hproj (DirectSum.of (fun i => wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) i z) = wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  intro i z
  exact DirectSum.toAddMonoid_of (fun i => wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj) i z

include hact hD in
theorem wittCharPModuleChosenTangentDirectSumMap_comparison :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  ∀ z : (⨁ i, wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj), tensorTargetDirectSumLeft A ι M (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) ((wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (wittCharPModuleChosenTangentDirectSumMap p A k ρ hρ n hn P Q hIP D F hact hD ι M hproj z)) = (DFinsupp.mapRange.addEquiv (fun i => wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj)) z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  intro z
  exact tensorTargetCanonicalDirectSum_square A ι M (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) (fun i => wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (fun i => wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) (wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (fun i => wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj) (fun i z => (congrArg (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj z)).trans (wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj z))) z

include hact hD in
theorem wittCharPModuleChosenTangentDirectSumMap_bijective :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  Function.Bijective (wittCharPModuleChosenTangentDirectSumMap p A k ρ hρ n hn P Q hIP D F hact hD ι M hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact tensorTargetCanonicalDirectSum_bijective A ι M (A ⊗[(wittCharPRestrictedSubring p A k ρ hρ n hn)] (P ⧸ Q)) (fun i => wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) (wittCharPModuleChosenTangent p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (fun i => wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj) (wittCharPModuleChosenTangentTensorEquiv p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (fun i => wittCharPModuleChosenTangentMap p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj) (fun i z => (congrArg (wittCharPModuleTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD (⨁ i, M i) hproj) (wittCharPModuleChosenTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj z)).trans (wittCharPModuleTangentEquiv_natural p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι M i) hproj (wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn P Q hIP D F hact hD (M i) hproj z)))

end VasiuICM
set_option pp.universes true
#check @VasiuICM.wittCharPModuleChosenTangentDirectSumMap
#print axioms VasiuICM.wittCharPModuleChosenTangentDirectSumMap
#check @VasiuICM.wittCharPModuleChosenTangentDirectSumMap_summand
#print axioms VasiuICM.wittCharPModuleChosenTangentDirectSumMap_summand
#check @VasiuICM.wittCharPModuleChosenTangentDirectSumMap_comparison
#print axioms VasiuICM.wittCharPModuleChosenTangentDirectSumMap_comparison
#check @VasiuICM.wittCharPModuleChosenTangentDirectSumMap_bijective
#print axioms VasiuICM.wittCharPModuleChosenTangentDirectSumMap_bijective

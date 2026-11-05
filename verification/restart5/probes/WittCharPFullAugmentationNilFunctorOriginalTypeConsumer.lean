import RequestProject.Reuse.WittCharPFullAugmentationNilFunctor
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
namespace WittCharPFullAugmentationNilFunctorOriginalConsumer
universe uA uk uX uP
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


include hact hD in
def wittCharPFullAugmentationNilFunctor_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP} := by
  exact VasiuICM.wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD

include hact hD in
def wittCharPFullAugmentationNilFunctorIso_originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) ≅ (wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) := by
  exact VasiuICM.wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD

variable (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y)
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj X = AddCommGrpCat.of (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  rfl
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  ((wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ).hom = (wittCharPUnitizationFullChosenCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  rfl
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X = AddCommGrpCat.ofHom (wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj).toAddMonoidHom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  rfl
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X = AddCommGrpCat.ofHom (wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj).symm.toAddMonoidHom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  rfl
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X ≫ (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X = 𝟙 ((wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj X) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact congrArg (fun z => z.app X) (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom_inv_id
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X ≫ (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X = 𝟙 ((wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).obj X) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact congrArg (fun z => z.app X) (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv_hom_id
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ ≫ (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app Y = (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.app X ≫ (wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).hom.naturality φ
example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ ≫ (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app Y = (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.app X ≫ (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj).map φ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact (wittCharPFullAugmentationNilFunctorIso p A k ρ hρ n hn P Q hIP D F hact hD hproj).inv.naturality φ
end WittCharPFullAugmentationNilFunctorOriginalConsumer
end VasiuICM

import RequestProject.Reuse.WittCharPAugmentationNilWindowNatTrans
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
namespace WittCharPAugmentationNilWindowNatTransOriginalConsumer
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

variable (P2 : Type uP) [AddCommGroup P2] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P2] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P2]
  (Q2 : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) (hIP2 : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2) ≤ Q2)
  (D2 : Q2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2) (F2 : P2 →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P2)
  (hact2 : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P2) (q : Q2), (q:P2) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D2 q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F2 v)
  (hD2 : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D2) = ⊤)

variable (a : P →ₗ[(wittCharPRestrictedSubring p A k ρ hρ n hn)] P2) (ha : ∀ q : Q, a (q:P) ∈ Q2)
  (haF : ∀ v, a (F v) = F2 (a v))
  (haD : ∀ q : Q, a (D q) = D2 ⟨a (q:P), ha q⟩)

include hact hD hact2 hD2 haF haD in
def originalType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) ⟶ (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2 : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2
  exact wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2

include hact hD hact2 hD2 haF haD in
theorem constructor_readback :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  (wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2) = ({
    app := fun X => AddCommGrpCat.ofHom (wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2)
    naturality := by
      intro X Y φ
      apply AddCommGrpCat.ext
      intro z
      exact (wittCharPUnitizationChosenWindowCokernelMap_natural p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD Y Y.nilpotent φ hproj hproj2 z).symm } : (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}) ⟶ (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2 : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP})) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2
  rfl

include hact hD hact2 hD2 haF haD in
theorem app_hom_readback :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  ∀ X : AugmentationNilAlgebra.{uA,uX} A, ((wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2).app X).hom = wittCharPUnitizationChosenWindowCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2 X
  rfl

include hact hD hact2 hD2 haF haD in
theorem naturality_field :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  ∀ (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) (hproj2 : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P2 ⧸ Q2)),
  ∀ (X Y : AugmentationNilAlgebra.{uA,uX} A) (φ : X ⟶ Y),
    (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}).map φ ≫ (wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2).app Y =
      (wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2).app X ≫ (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P2 Q2 hIP2 D2 F2 hact2 hD2 hproj2 : AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP}).map φ := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P2 (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q2 hIP2
  intro hproj hproj2 X Y φ
  exact (wittCharPAugmentationNilWindowNatTrans p A k ρ hρ n hn P Q hIP D F hact hD P2 Q2 hIP2 D2 F2 hact2 hD2 a ha haF haD hproj hproj2).naturality φ

end WittCharPAugmentationNilWindowNatTransOriginalConsumer
end VasiuICM

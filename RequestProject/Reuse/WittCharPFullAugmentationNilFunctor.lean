import RequestProject.Reuse.WittCharPUnitizationFullChosenCokernel
import RequestProject.Reuse.WittCharPAugmentationNilFunctorReadback
import RequestProject.Reuse.AddCommGrpFunctorOfNaturalMaps
noncomputable section
open TensorProduct CategoryTheory
namespace VasiuICM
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
def wittCharPFullAugmentationNilFunctor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP} := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact addCommGrpFunctorOfNaturalMaps (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj)
    (fun X : AugmentationNilAlgebra.{uA,uX} A => AddCommGrpCat.of (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj))
    (fun {X Y} φ => AddCommGrpCat.ofHom (wittCharPUnitizationFullChosenCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj))
    (fun X => wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj)
    (fun {X Y} φ x => wittCharPUnitizationFullChosenCokernelEquiv_natural p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj x)

include hact hD in
def wittCharPFullAugmentationNilFunctorIso :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) ≅ (wittCharPFullAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact addCommGrpFunctorOfNaturalMapsIso (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj)
    (fun X : AugmentationNilAlgebra.{uA,uX} A => AddCommGrpCat.of (wittCharPUnitizationFullChosenCokernel p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj))
    (fun {X Y} φ => AddCommGrpCat.ofHom (wittCharPUnitizationFullChosenCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj))
    (fun X => wittCharPUnitizationFullChosenCokernelEquiv p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj)
    (fun {X Y} φ x => wittCharPUnitizationFullChosenCokernelEquiv_natural p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj x)
end VasiuICM

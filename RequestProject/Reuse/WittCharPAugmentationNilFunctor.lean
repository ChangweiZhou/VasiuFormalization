import RequestProject.Reuse.AugmentationNilAlgebraCategory
import RequestProject.Reuse.WittCharPUnitizationChosenCokernel
import Mathlib.Algebra.Category.Grp.Basic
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
/-- The actual chosen-bound relative cokernels and their already proved maps form a functor. -/
def wittCharPAugmentationNilFunctor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  AugmentationNilAlgebra.{uA,uX} A ⥤ AddCommGrpCat.{max uA uX uP} := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  exact {
    obj := fun X => AddCommGrpCat.of (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj)
    map := fun {X Y} φ => AddCommGrpCat.ofHom (wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ hproj)
    map_id := by
      intro X
      apply AddCommGrpCat.ext
      intro z
      exact wittCharPUnitizationChosenCokernelMap_id p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj z
    map_comp := by
      intro X Y Z φ ψ
      apply AddCommGrpCat.ext
      intro z
      exact (wittCharPUnitizationChosenCokernelMap_comp p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD Y Y.nilpotent φ Z Z.nilpotent ψ hproj z).symm }

end VasiuICM

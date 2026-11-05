import RequestProject.Reuse.AugmentationNilDef80Criterion
import RequestProject.Reuse.WittCharPAugmentationNilFunctorZero
import RequestProject.Reuse.WittCharPAugmentationNilFunctorExact
import RequestProject.Reuse.WittCharPModuleChosenTangentLinear
import RequestProject.Reuse.WittCharPModuleChosenTangentDirectSum
import RequestProject.Reuse.WittCharPModuleChosenTangentFunctorReadback
noncomputable section
open TensorProduct CategoryTheory DirectSum
namespace VasiuICM
universe uA uk uP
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
/-- The original restricted-Witt weak-window construction satisfies the universe-relative
functorial Definition 80 criterion. No formal-scheme or full-Witt input identification is asserted. -/
def wittCharPAugmentationNil_def80 :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  AugmentationNilDef80Criterion A (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  refine {
    zero := ?_
    exact_row := ?_
    tangent_module := fun M => wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj
    tangent_scalar := ?_
    tangent_directSum := ?_
    tangent_base_finite_projective := ?_ }
  · intro X hX
    exact wittCharPAugmentationNilFunctor_subsingleton p A k ρ hρ n hn P Q hIP D F hact hD X hproj
  · intro Z X Y i q hi hq hex
    exact wittCharPAugmentationNilFunctor_map_shortExact p A k ρ hρ n hn P Q hIP D F hact hD Z X Y i q hi hq hex hproj
  · intro M
    letI : Module A (augmentationNilTangent A (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) M) := wittCharPModuleChosenTangentModule p A k ρ hρ n hn P Q hIP D F hact hD M hproj
    intro a z
    change a • z = (((squareZeroModuleNilFunctor A ⋙ (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj)).map
      (ModuleCat.ofHom (a • (LinearMap.id : M →ₗ[A] M)))).hom) z
    exact (wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn P Q hIP D F hact hD M hproj a z).trans
      (congrArg (fun f => f z) (wittCharPModuleChosenTangentMap_functor_map p A k ρ hρ n hn P Q hIP D F hact hD M M (a • (LinearMap.id : M →ₗ[A] M)) hproj)).symm
  · intro ι hι M
    have hm : augmentationNilTangentDirectSumMap A (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) ι M =
        wittCharPModuleChosenTangentDirectSumMap p A k ρ hρ n hn P Q hIP D F hact hD ι (fun i => M i) hproj := by
      apply DirectSum.addHom_ext
      intro i z
      exact (augmentationNilTangentDirectSumMap_summand A (wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj) ι M i z).trans
        ((congrArg (fun f => f z)
          (wittCharPModuleChosenTangentMap_functor_map p A k ρ hρ n hn P Q hIP D F hact hD (M i) (⨁ i, M i) (DirectSum.lof A ι (fun i => M i) i) hproj)).trans
          (wittCharPModuleChosenTangentDirectSumMap_summand p A k ρ hρ n hn P Q hIP D F hact hD ι (fun i => M i) hproj i z).symm)
    rw [hm]
    exact wittCharPModuleChosenTangentDirectSumMap_bijective p A k ρ hρ n hn P Q hIP D F hact hD ι (fun i => M i) hproj
  · exact wittCharPModuleChosenTangentAtBase_finite_projective p A k ρ hρ n hn P Q hIP D F hact hD hproj

end VasiuICM

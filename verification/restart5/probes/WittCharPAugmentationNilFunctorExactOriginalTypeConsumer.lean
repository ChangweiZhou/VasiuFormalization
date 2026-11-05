import RequestProject.Reuse.WittCharPAugmentationNilFunctorExact
noncomputable section
open TensorProduct CategoryTheory
open VasiuICM
namespace WittCharPAugmentationNilFunctorExactOriginalConsumer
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
theorem originalType (Z X Y : AugmentationNilAlgebra.{uA,uX} A)
    (i : Z ⟶ X) (q : X ⟶ Y)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (hex : Set.range i = {x | q x = 0}) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  Function.Injective (G.map i).hom ∧
    (G.map i).hom.range = (G.map q).hom.ker ∧ Function.Surjective (G.map q).hom := by
  exact VasiuICM.wittCharPAugmentationNilFunctor_map_shortExact p A k ρ hρ n hn P Q hIP D F hact hD Z X Y i q hi hq hex
end WittCharPAugmentationNilFunctorExactOriginalConsumer

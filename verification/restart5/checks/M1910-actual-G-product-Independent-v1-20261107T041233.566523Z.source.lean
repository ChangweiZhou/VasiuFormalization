import RequestProject.Reuse.WittCharPAugmentationNilFunctorProduct

noncomputable section
open TensorProduct CategoryTheory
namespace M1910ProductConsumer
open VasiuICM VasiuICM.AugmentationNilAlgebra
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

/-! Independent native-map consumer, deliberately restricted to uA test algebras. -/
include hact hD in
theorem independent
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  let E : G.obj (product X Y) ≃+ G.obj X × G.obj Y := wittCharPAugmentationNilFunctor_productEquiv.{uA,uk,uP} p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj;
  (∀ z, E z = ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)) ∧
  (∀ q, E.symm q = (G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2) ∧
  (∀ z, (G.map (productInl X Y)).hom ((G.map (productFst X Y)).hom z) + (G.map (productInr X Y)).hom ((G.map (productSnd X Y)).hom z) = z) ∧
  (∀ q : G.obj X × G.obj Y,
    ((G.map (productFst X Y)).hom ((G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2),
     (G.map (productSnd X Y)).hom ((G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2)) = q) ∧
  (∀ z z', E (z + z') = E z + E z') ∧
  Function.Injective (fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)) ∧
  Function.Surjective (fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G E
  refine ⟨fun _ => rfl, fun _ => rfl, ?_, ?_, E.map_add, E.injective, E.surjective⟩
  · intro z
    exact E.left_inv z
  · intro q
    exact E.right_inv q

end M1910ProductConsumer
#print axioms M1910ProductConsumer.independent

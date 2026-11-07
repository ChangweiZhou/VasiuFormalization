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

/-! The native original type, literal constructor, and all stored fields.
No arbitrary G, zero-map, exactness, or product-preservation premise is introduced.
The actual functor and product theorem are explicitly instantiated at uA,uk,uP.
-/
include hact hD in
def originalTypeConsumer
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  G.obj (product X Y) ≃+ G.obj X × G.obj Y := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  exact wittCharPAugmentationNilFunctor_productEquiv.{uA,uk,uP} p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj

include hact hD in
theorem originalConstructorConsumer
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  let E : G.obj (product X Y) ≃+ G.obj X × G.obj Y := wittCharPAugmentationNilFunctor_productEquiv.{uA,uk,uP} p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj;
  E.toEquiv = ({
    toFun := fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)
    invFun := fun q => (G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2
    left_inv := E.left_inv
    right_inv := E.right_inv
  } : G.obj (product X Y) ≃ G.obj X × G.obj Y) ∧
  E = ({
    toFun := fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)
    invFun := fun q => (G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2
    left_inv := E.left_inv
    right_inv := E.right_inv
    map_add' := fun z z' => Prod.ext ((G.map (productFst X Y)).hom.map_add z z') ((G.map (productSnd X Y)).hom.map_add z z')
  } : G.obj (product X Y) ≃+ G.obj X × G.obj Y) ∧
  E.toAddMonoidHom = ({
    toFun := fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)
    map_zero' := Prod.ext (G.map (productFst X Y)).hom.map_zero (G.map (productSnd X Y)).hom.map_zero
    map_add' := fun z z' => Prod.ext ((G.map (productFst X Y)).hom.map_add z z') ((G.map (productSnd X Y)).hom.map_add z z')
  } : G.obj (product X Y) →+ G.obj X × G.obj Y) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G E
  exact ⟨rfl, rfl, rfl⟩

include hact hD in
theorem originalFieldConsumer
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  let E : G.obj (product X Y) ≃+ G.obj X × G.obj Y := wittCharPAugmentationNilFunctor_productEquiv.{uA,uk,uP} p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj;
  E.toFun = (fun z => ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z)) ∧
  E.invFun = (fun q => (G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2) ∧
  (∀ z, (G.map (productInl X Y)).hom ((G.map (productFst X Y)).hom z) + (G.map (productInr X Y)).hom ((G.map (productSnd X Y)).hom z) = z) ∧
  (∀ q : G.obj X × G.obj Y,
    ((G.map (productFst X Y)).hom ((G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2),
     (G.map (productSnd X Y)).hom ((G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2)) = q) ∧
  (∀ z z', ((G.map (productFst X Y)).hom (z + z'), (G.map (productSnd X Y)).hom (z + z')) =
    ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z) + ((G.map (productFst X Y)).hom z', (G.map (productSnd X Y)).hom z')) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G E
  exact ⟨rfl, rfl, E.left_inv, E.right_inv, E.map_add'⟩

include hact hD in
/-- Literal original quotient objects and original induced homomorphisms. -/
theorem originalCokernelReadbackConsumer
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  G.obj X = AddCommGrpCat.of
    (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent P Q hIP D F hact hD hproj) ∧
  G.obj Y = AddCommGrpCat.of
    (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn Y Y.nilpotent P Q hIP D F hact hD hproj) ∧
  G.obj (product X Y) = AddCommGrpCat.of
    (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn (product X Y) (product X Y).nilpotent P Q hIP D F hact hD hproj) ∧
  (G.map (productFst X Y)).hom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (product X Y) (product X Y).nilpotent
      P Q hIP D F hact hD X X.nilpotent (productFst X Y) hproj ∧
  (G.map (productSnd X Y)).hom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn (product X Y) (product X Y).nilpotent
      P Q hIP D F hact hD Y Y.nilpotent (productSnd X Y) hproj ∧
  (G.map (productInl X Y)).hom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X X.nilpotent
      P Q hIP D F hact hD (product X Y) (product X Y).nilpotent (productInl X Y) hproj ∧
  (G.map (productInr X Y)).hom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn Y Y.nilpotent
      P Q hIP D F hact hD (product X Y) (product X Y).nilpotent (productInr X Y) hproj := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end M1910ProductConsumer
set_option pp.universes true
set_option pp.explicit true
#check @M1910ProductConsumer.originalTypeConsumer
#print axioms M1910ProductConsumer.originalTypeConsumer
#print axioms M1910ProductConsumer.originalConstructorConsumer
#print axioms M1910ProductConsumer.originalFieldConsumer

#print axioms M1910ProductConsumer.originalCokernelReadbackConsumer

#check @VasiuICM.wittCharPAugmentationNilFunctor_map_zero
#check @VasiuICM.wittCharPAugmentationNilFunctor_product_relations

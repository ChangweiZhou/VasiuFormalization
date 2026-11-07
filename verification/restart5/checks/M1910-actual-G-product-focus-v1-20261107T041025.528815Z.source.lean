import RequestProject.Reuse.AugmentationNilAlgebraProduct
import RequestProject.Reuse.NilpotentIdealAugmentationAlgebra
import RequestProject.Reuse.WittCharPAugmentationNilFunctorZero
import RequestProject.Reuse.WittCharPAugmentationNilFunctorExact
import RequestProject.Reuse.SplitExactAddProduct

/-!
# The actual augmentation-nilpotent G functor preserves products

Both test algebras are deliberately in universe uA. The zero-map assertion
is derived through the actual bottom ideal with nilpotence bound 1 and the
existing actual-G subsingleton theorem. Exactness is discharged by the
existing actual-G exact-row theorem. No exactness, zero-map, decomposition,
or product-preservation assumption is added to the original weak-window data.

This source was reconstructed after source1091 recovery; it is not claimed
to be byte-identical to any missing M1910 draft.
-/

noncomputable section
open CategoryTheory
namespace VasiuICM.AugmentationNilAlgebra
universe uA
variable (A : Type uA) [CommRing A]

/-- The native bottom ideal, with the positive nilpotence bound exactly 1. -/
abbrev bottomIdeal : AugmentationNilAlgebra.{uA,uA} A :=
  NilpotentIdealAugmentation.ofPositivePowEqBot A A (⊥ : Ideal A)
    1 Nat.zero_lt_one (pow_one _)

instance bottomIdeal_subsingleton : Subsingleton (bottomIdeal A) := by
  refine ⟨fun x y => Subtype.ext ?_⟩
  exact (Ideal.mem_bot.mp x.property).trans (Ideal.mem_bot.mp y.property).symm

end VasiuICM.AugmentationNilAlgebra

noncomputable section
open TensorProduct CategoryTheory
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

open AugmentationNilAlgebra

include hact hD in
/-- Actual G sends the actual zero algebra map to the zero additive map.
The proof factors through the bottom ideal, rather than assuming functoriality
alone preserves zero morphisms. -/
theorem wittCharPAugmentationNilFunctor_map_zero
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (0 : X →ₙₐ[A] Y)).hom = 0 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  let Z : AugmentationNilAlgebra.{uA,uA} A := bottomIdeal A
  letI : Subsingleton Z := bottomIdeal_subsingleton A
  letI : Subsingleton (G.obj Z) :=
    wittCharPAugmentationNilFunctor_subsingleton p A k ρ hρ n hn P Q hIP D F hact hD Z hproj
  let a : X ⟶ Z := (0 : X →ₙₐ[A] Z)
  let b : Z ⟶ Y := (0 : Z →ₙₐ[A] Y)
  have hab : a ≫ b = (0 : X →ₙₐ[A] Y) := rfl
  apply AddMonoidHom.ext
  intro x
  change (G.map (0 : X →ₙₐ[A] Y)).hom x = 0
  rw [← hab, G.map_comp]
  change (G.map b).hom ((G.map a).hom x) = 0
  rw [Subsingleton.elim ((G.map a).hom x) 0, map_zero]

include hact hD in
/-- The four split identities and exactness for the actual G-product maps.
All five facts are conclusions from the original weak-window hypotheses. -/
theorem wittCharPAugmentationNilFunctor_product_relations
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  let p₁ : G.obj (product X Y) →+ G.obj X := (G.map (productFst X Y)).hom;
  let r : G.obj (product X Y) →+ G.obj Y := (G.map (productSnd X Y)).hom;
  let j : G.obj X →+ G.obj (product X Y) := (G.map (productInl X Y)).hom;
  let i : G.obj Y →+ G.obj (product X Y) := (G.map (productInr X Y)).hom;
  p₁.comp j = AddMonoidHom.id (G.obj X) ∧
    r.comp i = AddMonoidHom.id (G.obj Y) ∧
    p₁.comp i = 0 ∧ r.comp j = 0 ∧ i.range = p₁.ker := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro p₁ r j i
  have compHom {U V T : AugmentationNilAlgebra.{uA,uA} A}
      (f : U ⟶ V) (g : V ⟶ T) :
      (G.map g).hom.comp (G.map f).hom = (G.map (g.comp f)).hom :=
    (congrArg (fun h : G.obj U ⟶ G.obj T => h.hom) (G.map_comp f g)).symm
  have idHom (U : AugmentationNilAlgebra.{uA,uA} A) :
      (G.map (NonUnitalAlgHom.id A U)).hom = AddMonoidHom.id (G.obj U) :=
    congrArg (fun h : G.obj U ⟶ G.obj U => h.hom) (G.map_id U)
  have hpj : p₁.comp j = AddMonoidHom.id (G.obj X) := by
    change (G.map (productFst X Y)).hom.comp (G.map (productInl X Y)).hom = _
    rw [compHom, product_fst_inl]
    exact idHom X
  have hri : r.comp i = AddMonoidHom.id (G.obj Y) := by
    change (G.map (productSnd X Y)).hom.comp (G.map (productInr X Y)).hom = _
    rw [compHom, product_snd_inr]
    exact idHom Y
  have hpi : p₁.comp i = 0 := by
    change (G.map (productFst X Y)).hom.comp (G.map (productInr X Y)).hom = _
    rw [compHom, product_fst_inr]
    exact wittCharPAugmentationNilFunctor_map_zero p A k ρ hρ n hn P Q hIP D F hact hD Y X hproj
  have hrj : r.comp j = 0 := by
    change (G.map (productSnd X Y)).hom.comp (G.map (productInl X Y)).hom = _
    rw [compHom, product_snd_inl]
    exact wittCharPAugmentationNilFunctor_map_zero p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj
  have hi : Function.Injective (productInr X Y) := by
    intro y y' h
    exact congrArg Prod.snd h
  have hq : Function.Surjective (productFst X Y) := by
    intro x
    exact ⟨(x, 0), rfl⟩
  have hex : Set.range (productInr X Y) = {z | productFst X Y z = 0} := by
    apply Set.ext
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · intro hz
      exact ⟨z.2, Prod.ext hz.symm rfl⟩
  have he := wittCharPAugmentationNilFunctor_map_shortExact p A k ρ hρ n hn
    P Q hIP D F hact hD Y (product X Y) X (productInr X Y) (productFst X Y)
    hi hq hex hproj
  exact ⟨hpj, hri, hpi, hrj, he.2.1⟩

include hact hD in
/-- The actual G-product equivalence. Its forward map consists literally of
G applied to the native two projections; its inverse is the sum of G applied
to the native inclusions. -/
def wittCharPAugmentationNilFunctor_productEquiv
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  G.obj (product X Y) ≃+ G.obj X × G.obj Y := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  let p₁ : G.obj (product X Y) →+ G.obj X := (G.map (productFst X Y)).hom
  let r : G.obj (product X Y) →+ G.obj Y := (G.map (productSnd X Y)).hom
  let j : G.obj X →+ G.obj (product X Y) := (G.map (productInl X Y)).hom
  let i : G.obj Y →+ G.obj (product X Y) := (G.map (productInr X Y)).hom
  have h := wittCharPAugmentationNilFunctor_product_relations p A k ρ hρ n hn
    P Q hIP D F hact hD X Y hproj
  exact VasiuSplitExactAddProduct.splitExactAddProductEquiv i r j p₁
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

include hact hD in
@[simp] theorem wittCharPAugmentationNilFunctor_productEquiv_apply
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (z : G.obj (product X Y)) →
  wittCharPAugmentationNilFunctor_productEquiv p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj z =
    ((G.map (productFst X Y)).hom z, (G.map (productSnd X Y)).hom z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro z
  rfl

include hact hD in
@[simp] theorem wittCharPAugmentationNilFunctor_productEquiv_symm_apply
    (X Y : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (q : G.obj X × G.obj Y) →
  (wittCharPAugmentationNilFunctor_productEquiv p A k ρ hρ n hn P Q hIP D F hact hD X Y hproj).symm q =
    (G.map (productInl X Y)).hom q.1 + (G.map (productInr X Y)).hom q.2 := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro z
  rfl

end VasiuICM

set_option pp.universes true
#check @VasiuICM.wittCharPAugmentationNilFunctor_productEquiv
#print axioms VasiuICM.AugmentationNilAlgebra.bottomIdeal
#print axioms VasiuICM.AugmentationNilAlgebra.bottomIdeal_subsingleton
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_zero
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_product_relations
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_productEquiv
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_productEquiv_apply
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_productEquiv_symm_apply

import RequestProject.Reuse.WittCharPAugmentationNilFunctorProduct
import RequestProject.Reuse.TruncatedPolynomialAnnihilatedEvaluation

/-!
Actual G-addition and bounded evaluation translation along an annihilated image.
The original weak-window hypotheses are retained. The product decomposition is
obtained from the actual G-product equivalence, not supplied as an assumption.
All test algebras and the coordinate type live in the common base universe uA.
The two explicit augmentation bounds use the same exponent d+1; the product
bound is derived. The native multiplications are retained throughout.

This leaf asserts no
first-order derivative, compatible universal value, coordinate-fiber bijection,
representation theorem, global tuple-map additivity, or square-zero ideal.
-/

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


open AugmentationNilAlgebra TruncatedPolynomialNilAlgebra TruncatedPolynomialNilEvaluation

include hact hD in
/-- The two actual G-projection components reconstruct every element.
This is the inverse law of the derived product equivalence. -/
theorem wittCharPAugmentationNilFunctor_product_decomposition
    (N I : AugmentationNilAlgebra.{uA,uA} A) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (z : G.obj (product N I)) →
  z = (G.map (productInl N I)).hom ((G.map (productFst N I)).hom z) +
    (G.map (productInr N I)).hom ((G.map (productSnd N I)).hom z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro z
  exact ((wittCharPAugmentationNilFunctor_productEquiv p A k ρ hρ n hn P Q hIP D F hact hD N I hproj).left_inv z).symm

include hact hD in
/-- G applied to the actual annihilated-image addition map is the sum of the
actual first projection and the actual second projection followed by G(ι).
Only this specific morphism is used; no additivity on morphism sets is assumed. -/
theorem wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition
    (N I : AugmentationNilAlgebra.{uA,uA} A)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (annihilatedIdealAddition A N I ι h : product N I ⟶ N)).hom =
    (G.map (productFst N I)).hom +
      (G.map (ι : I ⟶ N)).hom.comp (G.map (productSnd N I)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  let a : product N I ⟶ N := annihilatedIdealAddition A N I ι h
  have compHom {U V T : AugmentationNilAlgebra.{uA,uA} A}
      (f : U ⟶ V) (g : V ⟶ T) :
      (G.map g).hom.comp (G.map f).hom = (G.map (g.comp f)).hom :=
    (congrArg (fun v : G.obj U ⟶ G.obj T => v.hom) (G.map_comp f g)).symm
  have hal : a.comp (productInl N I) = NonUnitalAlgHom.id A N :=
    annihilatedIdealAddition_comp_inl A N I ι h
  have har : a.comp (productInr N I) = ι :=
    annihilatedIdealAddition_comp_inr A N I ι h
  have hl : (G.map a).hom.comp (G.map (productInl N I)).hom =
      AddMonoidHom.id (G.obj N) := by
    rw [compHom, hal]
    exact congrArg (fun v : G.obj N ⟶ G.obj N => v.hom) (G.map_id N)
  have hr : (G.map a).hom.comp (G.map (productInr N I)).hom =
      (G.map (ι : I ⟶ N)).hom := by
    rw [compHom, har]
  apply AddMonoidHom.ext
  intro z
  change (G.map a).hom z =
    (G.map (productFst N I)).hom z +
      (G.map (ι : I ⟶ N)).hom ((G.map (productSnd N I)).hom z)
  have hz := wittCharPAugmentationNilFunctor_product_decomposition
    p A k ρ hρ n hn P Q hIP D F hact hD N I hproj z
  calc
    (G.map a).hom z = (G.map a).hom
        ((G.map (productInl N I)).hom ((G.map (productFst N I)).hom z) +
          (G.map (productInr N I)).hom ((G.map (productSnd N I)).hom z)) :=
      congrArg (G.map a).hom hz
    _ = (G.map a).hom ((G.map (productInl N I)).hom ((G.map (productFst N I)).hom z)) +
        (G.map a).hom ((G.map (productInr N I)).hom ((G.map (productSnd N I)).hom z)) :=
      (G.map a).hom.map_add _ _
    _ = (G.map (productFst N I)).hom z +
        (G.map (ι : I ⟶ N)).hom ((G.map (productSnd N I)).hom z) := by
      exact congrArg₂ (· + ·)
        (DFunLike.congr_fun hl ((G.map (productFst N I)).hom z))
        (DFunLike.congr_fun hr ((G.map (productSnd N I)).hom z))

include hact hD in
/-- Pointwise readback for an arbitrary actual G-product element. -/
theorem wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition_apply
    (N I : AugmentationNilAlgebra.{uA,uA} A)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (z : G.obj (product N I)) →
  (G.map (annihilatedIdealAddition A N I ι h : product N I ⟶ N)).hom z =
    (G.map (productFst N I)).hom z +
      (G.map (ι : I ⟶ N)).hom ((G.map (productSnd N I)).hom z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro z
  exact DFunLike.congr_fun (wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition
    p A k ρ hρ n hn P Q hIP D F hact hD N I ι h hproj) z

include hact hD in
/-- Translation for the actual bounded evaluation maps, as equality of actual
additive homomorphisms. The common product bound is proved from hN and hI. -/
theorem wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
    (σ : Type uA) (N I : AugmentationNilAlgebra.{uA,uA} A)
    (x : σ → N) (i : σ → I) (d : ℕ)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (d + 1) = ⊥)
    (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (d + 1) = ⊥)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (evaluation A σ N (fun j => x j + ι (i j)) d hN : object A σ d ⟶ N)).hom =
    (G.map (evaluation A σ N x d hN : object A σ d ⟶ N)).hom +
      (G.map (ι : I ⟶ N)).hom.comp
        (G.map (evaluation A σ I i d hI : object A σ d ⟶ I)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  let hP := productBound A N I d hN hI
  let e : object A σ d ⟶ product N I :=
    evaluation A σ (product N I) (fun j => (x j, i j)) d hP
  let a : product N I ⟶ N := annihilatedIdealAddition A N I ι h
  have ha : evaluation A σ N (fun j => x j + ι (i j)) d hN = a.comp e :=
    evaluation_annihilated_addition_commonBound A σ N I x i d hN hI ι h
  have hf : (productFst N I).comp e = evaluation A σ N x d hN :=
    evaluation_product_fst A σ N I x i d hP hN
  have hs : (productSnd N I).comp e = evaluation A σ I i d hI :=
    evaluation_product_snd A σ N I x i d hP hI
  have compApply {U V T : AugmentationNilAlgebra.{uA,uA} A}
      (f : U ⟶ V) (g : V ⟶ T) (u : G.obj U) :
      (G.map (g.comp f)).hom u = (G.map g).hom ((G.map f).hom u) := by
    change (G.map (f ≫ g)).hom u = _
    rw [G.map_comp]
    rfl
  apply AddMonoidHom.ext
  intro u
  change (G.map (evaluation A σ N (fun j => x j + ι (i j)) d hN : object A σ d ⟶ N)).hom u =
    (G.map (evaluation A σ N x d hN : object A σ d ⟶ N)).hom u +
      (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A σ I i d hI : object A σ d ⟶ I)).hom u)
  calc
    (G.map (evaluation A σ N (fun j => x j + ι (i j)) d hN : object A σ d ⟶ N)).hom u =
        (G.map a).hom ((G.map e).hom u) := by
      rw [ha]
      exact compApply e a u
    _ = (G.map (productFst N I)).hom ((G.map e).hom u) +
        (G.map (ι : I ⟶ N)).hom ((G.map (productSnd N I)).hom ((G.map e).hom u)) :=
      wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition_apply
        p A k ρ hρ n hn P Q hIP D F hact hD N I ι h hproj ((G.map e).hom u)
    _ = (G.map (evaluation A σ N x d hN : object A σ d ⟶ N)).hom u +
        (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A σ I i d hI : object A σ d ⟶ I)).hom u) := by
      rw [← compApply e (productFst N I) u,
        ← compApply e (productSnd N I) u, hf, hs]

include hact hD in
/-- The same identity at any u in the actual G-value of the truncated test.
The element u is arbitrary; no compatibility or universality is assumed. -/
theorem wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition_apply
    (σ : Type uA) (N I : AugmentationNilAlgebra.{uA,uA} A)
    (x : σ → N) (i : σ → I) (d : ℕ)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (d + 1) = ⊥)
    (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (d + 1) = ⊥)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (u : G.obj (object A σ d)) →
  (G.map (evaluation A σ N (fun j => x j + ι (i j)) d hN : object A σ d ⟶ N)).hom u =
    (G.map (evaluation A σ N x d hN : object A σ d ⟶ N)).hom u +
      (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A σ I i d hI : object A σ d ⟶ I)).hom u) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro u
  exact DFunLike.congr_fun (wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
    p A k ρ hρ n hn P Q hIP D F hact hD σ N I x i d hN hI ι h hproj) u

end VasiuICM

set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.wittCharPAugmentationNilFunctor_product_decomposition
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_product_decomposition
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition_apply
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition_apply
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition_apply
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition_apply

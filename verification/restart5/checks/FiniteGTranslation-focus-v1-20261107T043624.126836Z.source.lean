import RequestProject.Reuse.WittCharPAugmentationNilFunctorAnnihilatedEvaluation

/-!
Finite-variable extension, separate from the checked common-uA leaf.
The variable type is literally Fin r; the source is finiteObject A r d, whose
carrier universe is uA at arbitrary base universe uA. There is no coordinate
lift and no change to the multiplication, scalars, bounds, or weak-window data.
This copies the short functorial proof through the actual product evaluation,
using the checked actual G-addition theorem, not an unjustified specialization
of a theorem requiring a variable type in Type uA.

This leaf claims no derivative, compatible universal
value, coordinate bijection, representation theorem, or global tuple additivity.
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
/-- Translation for the actual bounded evaluation maps, as equality of actual
additive homomorphisms. The common product bound is proved from hN and hI. -/
theorem wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition
    (r : ℕ) (N I : AugmentationNilAlgebra.{uA,uA} A)
    (x : (Fin r) → N) (i : (Fin r) → I) (d : ℕ)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (d + 1) = ⊥)
    (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (d + 1) = ⊥)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (evaluation A (Fin r) N (fun j => x j + ι (i j)) d hN : finiteObject A r d ⟶ N)).hom =
    (G.map (evaluation A (Fin r) N x d hN : finiteObject A r d ⟶ N)).hom +
      (G.map (ι : I ⟶ N)).hom.comp
        (G.map (evaluation A (Fin r) I i d hI : finiteObject A r d ⟶ I)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  let hP := productBound A N I d hN hI
  let e : finiteObject A r d ⟶ product N I :=
    evaluation A (Fin r) (product N I) (fun j => (x j, i j)) d hP
  let a : product N I ⟶ N := annihilatedIdealAddition A N I ι h
  have ha : evaluation A (Fin r) N (fun j => x j + ι (i j)) d hN = a.comp e :=
    evaluation_annihilated_addition_commonBound A (Fin r) N I x i d hN hI ι h
  have hf : (productFst N I).comp e = evaluation A (Fin r) N x d hN :=
    evaluation_product_fst A (Fin r) N I x i d hP hN
  have hs : (productSnd N I).comp e = evaluation A (Fin r) I i d hI :=
    evaluation_product_snd A (Fin r) N I x i d hP hI
  have compApply {U V T : AugmentationNilAlgebra.{uA,uA} A}
      (f : U ⟶ V) (g : V ⟶ T) (u : G.obj U) :
      (G.map (g.comp f)).hom u = (G.map g).hom ((G.map f).hom u) := by
    change (G.map (f ≫ g)).hom u = _
    rw [G.map_comp]
    rfl
  apply AddMonoidHom.ext
  intro u
  change (G.map (evaluation A (Fin r) N (fun j => x j + ι (i j)) d hN : finiteObject A r d ⟶ N)).hom u =
    (G.map (evaluation A (Fin r) N x d hN : finiteObject A r d ⟶ N)).hom u +
      (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A (Fin r) I i d hI : finiteObject A r d ⟶ I)).hom u)
  calc
    (G.map (evaluation A (Fin r) N (fun j => x j + ι (i j)) d hN : finiteObject A r d ⟶ N)).hom u =
        (G.map a).hom ((G.map e).hom u) := by
      rw [ha]
      exact compApply e a u
    _ = (G.map (productFst N I)).hom ((G.map e).hom u) +
        (G.map (ι : I ⟶ N)).hom ((G.map (productSnd N I)).hom ((G.map e).hom u)) :=
      wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition_apply
        p A k ρ hρ n hn P Q hIP D F hact hD N I ι h hproj ((G.map e).hom u)
    _ = (G.map (evaluation A (Fin r) N x d hN : finiteObject A r d ⟶ N)).hom u +
        (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A (Fin r) I i d hI : finiteObject A r d ⟶ I)).hom u) := by
      rw [← compApply e (productFst N I) u,
        ← compApply e (productSnd N I) u, hf, hs]

include hact hD in
/-- The same identity at any u in the actual G-value of the truncated test.
The element u is arbitrary; no compatibility or universality is assumed. -/
theorem wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition_apply
    (r : ℕ) (N I : AugmentationNilAlgebra.{uA,uA} A)
    (x : (Fin r) → N) (i : (Fin r) → I) (d : ℕ)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (d + 1) = ⊥)
    (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (d + 1) = ⊥)
    (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (u : G.obj (finiteObject A r d)) →
  (G.map (evaluation A (Fin r) N (fun j => x j + ι (i j)) d hN : finiteObject A r d ⟶ N)).hom u =
    (G.map (evaluation A (Fin r) N x d hN : finiteObject A r d ⟶ N)).hom u +
      (G.map (ι : I ⟶ N)).hom ((G.map (evaluation A (Fin r) I i d hI : finiteObject A r d ⟶ I)).hom u) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj G
  intro u
  exact DFunLike.congr_fun (wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition
    p A k ρ hρ n hn P Q hIP D F hact hD r N I x i d hN hI ι h hproj) u


end VasiuICM
set_option pp.universes true
set_option pp.explicit true
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition
#check @VasiuICM.wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition_apply
#print axioms VasiuICM.wittCharPAugmentationNilFunctor_map_finiteEvaluation_annihilated_addition_apply

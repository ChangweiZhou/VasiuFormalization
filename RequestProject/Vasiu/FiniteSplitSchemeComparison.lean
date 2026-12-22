import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Comparison on finite split schemes

The component maps from the coefficient scheme determine morphisms from a
finite split scheme and its relative square. This uses the actual finite
coproduct isomorphism and the tensor-product splitting over any commutative
ring; no assertion about field-valued points is needed.
-/
noncomputable section
namespace VasiuICM.FiniteSplitSchemeComparison
open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct
universe u
variable (A : Type u) [CommRing A] (ι : Type u) [Fintype ι] [DecidableEq ι]

theorem specPi_hom_ext {X : Scheme.{u}}
    {f g : Spec (CommRingCat.of (ι → A)) ⟶ X}
    (h : ∀ i, Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => A) i)) ≫ f =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => A) i)) ≫ g) : f = g := by
  apply (cancel_epi (sigmaSpec (fun _ : ι => CommRingCat.of A))).mp
  apply Sigma.hom_ext
  intro i
  simpa only [ι_sigmaSpec_assoc] using! h i

def splitStructure : Spec (CommRingCat.of (ι → A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (ι → A)))

def splitSection (i : ι) : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (ι → A)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => A) i))

@[reassoc] theorem splitSection_over (i : ι) :
    splitSection A ι i ≫ splitStructure A ι = 𝟙 _ := by
  rw [splitSection, splitStructure, ← Spec.map_comp]
  exact Spec.map_id _

def splitSectionPair (i j : ι) : Spec (CommRingCat.of A) ⟶
    pullback (splitStructure A ι) (splitStructure A ι) :=
  pullback.lift (splitSection A ι i) (splitSection A ι j)
    (by rw [splitSection_over, splitSection_over])

def tensorEvaluation (i j : ι) : (ι → A) ⊗[A] (ι → A) →ₐ[A] A :=
  (Pi.evalAlgHom A (fun _ : ι => A) i).comp
    ((Pi.evalAlgHom A (fun _ : ι => ι → A) j).comp
      (Algebra.TensorProduct.piScalarRight A A (ι → A) ι).toAlgHom)

@[simp] theorem tensorEvaluation_tmul (i j : ι) (x y : ι → A) :
    tensorEvaluation A ι i j (x ⊗ₜ[A] y) = x i * y j := by
  change (Algebra.TensorProduct.piScalarRight A A (ι → A) ι (x ⊗ₜ[A] y) j) i = _
  rw [Algebra.TensorProduct.piScalarRight_tmul_apply]
  change y j * x i = x i * y j
  exact mul_comm _ _

theorem specTensor_hom_ext {X : Scheme.{u}}
    {f g : Spec (CommRingCat.of ((ι → A) ⊗[A] (ι → A))) ⟶ X}
    (h : ∀ i j, Spec.map (CommRingCat.ofHom (tensorEvaluation A ι i j).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (tensorEvaluation A ι i j).toRingHom) ≫ g) : f = g := by
  let e := Algebra.TensorProduct.piScalarRight A A (ι → A) ι
  let eS := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  apply (cancel_epi eS.hom).mp
  apply specPi_hom_ext (ι → A) ι
  intro j
  apply specPi_hom_ext A ι
  intro i
  change Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => A) i)) ≫
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => ι → A) j)) ≫
        (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ f)) =
    Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => A) i)) ≫
      (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => ι → A) j)) ≫
        (Spec.map (CommRingCat.ofHom e.toRingHom) ≫ g))
  simp only [← Category.assoc, ← Spec.map_comp]
  exact h i j

@[reassoc] theorem tensorEvaluation_pair (i j : ι) :
    Spec.map (CommRingCat.ofHom (tensorEvaluation A ι i j).toRingHom) ≫
      (pullbackSpecIso A (ι → A) (ι → A)).inv = splitSectionPair A ι i j := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp]
    simp only [splitSectionPair, splitStructure, pullback.lift_fst, splitSection]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change tensorEvaluation A ι i j (x ⊗ₜ[A] (1 : ι → A)) = x i
    rw [tensorEvaluation_tmul]
    exact mul_one _
  · rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
    simp only [splitSectionPair, splitStructure, pullback.lift_snd, splitSection]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change tensorEvaluation A ι i j ((1 : ι → A) ⊗ₜ[A] x) = x j
    rw [tensorEvaluation_tmul]
    exact one_mul _

/-- Actual maps from the relative square are determined on its coefficient-ring
components, including when the coefficient ring is nonreduced. -/
theorem splitPullback_hom_ext {X : Scheme.{u}}
    {f g : pullback (splitStructure A ι) (splitStructure A ι) ⟶ X}
    (h : ∀ i j, splitSectionPair A ι i j ≫ f = splitSectionPair A ι i j ≫ g) :
    f = g := by
  apply (cancel_epi (pullbackSpecIso A (ι → A) (ι → A)).inv).mp
  apply specTensor_hom_ext A ι
  intro i j
  simpa only [tensorEvaluation_pair_assoc] using! h i j

end VasiuICM.FiniteSplitSchemeComparison

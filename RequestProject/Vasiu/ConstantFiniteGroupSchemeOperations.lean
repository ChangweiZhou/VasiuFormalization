import RequestProject.Vasiu.FiniteSplitSchemeComparison
import RequestProject.Verified.ConstantFiniteGroupHopf

/-! # Scheme multiplication of the existing constant finite Hopf group

This applies Spec to the already constructed Hopf comultiplication and checks
its restriction on each coefficient-ring component of the relative square.
-/
noncomputable section
namespace VasiuICM.ConstantFiniteGroupSchemeOperations
open AlgebraicGeometry CategoryTheory Limits FiniteSplitSchemeComparison
open scoped TensorProduct
universe u
variable (A : Type u) [CommRing A] (G : Type u)
  [AddCommGroup G] [Fintype G] [DecidableEq G]

def constantComultiplication : (G → A) →ₐ[A] (G → A) ⊗[A] (G → A) :=
  Bialgebra.comulAlgHom A (ConstantGroupHopf.Coord A G)

theorem tensorEvaluation_comultiplication (i j : G) (f : G → A) :
    tensorEvaluation A G i j (constantComultiplication A G f) = f (i + j) := by
  change tensorEvaluation A G i j (ConstantGroupHopf.comulL (R := A) f) = _
  rw [ConstantGroupHopf.comulL_apply]
  change tensorEvaluation A G i j
    (∑ g : G, ∑ h : G, f (g + h) •
      ((ConstantGroupHopf.delta (R := A) g : G → A) ⊗ₜ[A]
        (ConstantGroupHopf.delta (R := A) h : G → A))) = f (i + j)
  have hdelta (g h : G) :
      tensorEvaluation A G i j
        ((ConstantGroupHopf.delta (R := A) g : G → A) ⊗ₜ[A]
          (ConstantGroupHopf.delta (R := A) h : G → A)) =
        (if i = g then 1 else 0) * (if j = h then 1 else 0) := by
    calc
      _ = ConstantGroupHopf.delta (R := A) g i *
          ConstantGroupHopf.delta (R := A) h j := tensorEvaluation_tmul A G i j _ _
      _ = _ := by rw [ConstantGroupHopf.delta_apply, ConstantGroupHopf.delta_apply]
  calc
    _ = ∑ g : G, ∑ h : G,
        f (g + h) * ((if i = g then 1 else 0) * (if j = h then 1 else 0)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro h _
      calc
        _ = f (g + h) • tensorEvaluation A G i j
            ((ConstantGroupHopf.delta (R := A) g : G → A) ⊗ₜ[A]
              (ConstantGroupHopf.delta (R := A) h : G → A)) :=
          (tensorEvaluation A G i j).toLinearMap.map_smul _ _
        _ = _ := by rw [hdelta, smul_eq_mul]
    _ = _ := by simp [mul_ite, ite_mul]

def constantMultiplication :
    pullback (splitStructure A G) (splitStructure A G) ⟶ Spec (CommRingCat.of (G → A)) :=
  (pullbackSpecIso A (G → A) (G → A)).hom ≫
    Spec.map (CommRingCat.ofHom (constantComultiplication A G).toRingHom)

@[reassoc] theorem splitSectionPair_multiplication (i j : G) :
    splitSectionPair A G i j ≫ constantMultiplication A G = splitSection A G (i + j) := by
  rw [← tensorEvaluation_pair, constantMultiplication, Category.assoc,
    Iso.inv_hom_id_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  exact tensorEvaluation_comultiplication A G i j f

/-- The constant multiplication is determined by the given finite group law
as an equality of scheme maps. -/
theorem multiplication_eq_of_sections
    (m : pullback (splitStructure A G) (splitStructure A G) ⟶
      Spec (CommRingCat.of (G → A)))
    (h : ∀ i j, splitSectionPair A G i j ≫ m = splitSection A G (i + j)) :
    m = constantMultiplication A G := by
  apply splitPullback_hom_ext A G
  intro i j
  rw [h, splitSectionPair_multiplication]

end VasiuICM.ConstantFiniteGroupSchemeOperations

import RequestProject.Vasiu.SaturatedOpenGraphIso
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! Genuine arbitrary-target descent along the same saturated restriction.
No categorical quotient of that open is supplied as a hypothesis. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) (U : X.Opens) (V : Y.Opens)
variable (hUV : q ⁻¹ᵁ V = U) {ι : Type}
variable (a : ι → (X ⟶ X)) (ha : ∀ i, a i ≫ q = q)
variable (hU : ∀ i, a i ⁻¹ᵁ U = U)
variable (l : ι → (X ⟶ pullback q q))
variable (hf : ∀ i, l i ≫ pullback.fst q q = 𝟙 X)
variable (hs : ∀ i, l i ≫ pullback.snd q q = a i)

include ha hf hs in
theorem saturatedOpenRestriction_descent
    [IsFinite q] [Etale q] [Surjective q] [Surjective (Sigma.desc l)]
    (hd : Pairwise fun i j => Disjoint (Set.range (l i)) (Set.range (l j)))
    {Z : Scheme} (f : U.toScheme ⟶ Z)
    (hinv : ∀ i, stableOpenMap U (a i) (hU i) ≫ f = f) :
    ∃! g : V.toScheme ⟶ Z, saturatedOpenRestriction q U V hUV ≫ g = f := by
  let L := fun i => saturatedOpenGraph q U V hUV (a i) (ha i) (hU i)
  letI : IsIso (Sigma.desc L) :=
    saturatedOpenGraphs_isIso q U V hUV a ha hU l hf hs hd
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    (saturatedOpenRestriction q U V hUV) f
  apply (cancel_epi (Sigma.desc L)).mp
  apply Sigma.hom_ext
  intro i
  simp only [← Category.assoc, Sigma.ι_desc, L, saturatedOpenGraph_fst,
    saturatedOpenGraph_snd, Category.id_comp, hinv]

#print axioms saturatedOpenRestriction_descent
end VasiuICM

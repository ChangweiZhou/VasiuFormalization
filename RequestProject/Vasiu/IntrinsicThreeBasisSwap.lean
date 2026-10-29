import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Swapping the two actual sections preserves the full intrinsic graph-ideal
basis condition. This is the matrix S, not a conjugated adelic deck matrix. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace AlgebraicGeometry

theorem graphOver_kernel_eq_of_eq {B X T : Scheme.{u}} (f : X ⟶ B)
    {t : T ⟶ B} (a b : T ⟶ X) (ha : a ≫ f = t) (hb : b ≫ f = t)
    (h : a = b) : (graphOver f a ha).ker = (graphOver f b hb).ker := by
  subst b
  rfl

theorem prodKerGraph_eq_of_reindex {B X T : Scheme.{u}} (f : X ⟶ B)
    {t : T ⟶ B} {n : ℕ} (a b : Fin n → (T ⟶ X))
    (ha : ∀ i, a i ≫ f = t) (hb : ∀ i, b i ≫ f = t)
    (e : Fin n ≃ Fin n) (h : ∀ i, a i = b (e i)) :
    prodKerGraph f a ha = prodKerGraph f b hb := by
  rw [prodKerGraph_eq_prod,prodKerGraph_eq_prod]
  calc
    _ = ∏ i, (graphOver f (b (e i)) (hb (e i))).ker := by
      apply Finset.prod_congr rfl
      intro i hi
      exact graphOver_kernel_eq_of_eq f (a i) (b (e i)) (ha i) (hb (e i)) (h i)
    _ = _ := Equiv.prod_comp e (fun i => (graphOver f (b i) (hb i)).ker)

end AlgebraicGeometry

namespace VasiuICM.CommGroupSchemeOver

/-- Transpose the row-major 3 by 3 list of section combinations. -/
def threeBasisSwapIndex : Fin 9 ≃ Fin 9 :=
  (finProdFinEquiv (m := 3) (n := 3)).symm.trans
    ((Equiv.prodComm (Fin 3) (Fin 3)).trans finProdFinEquiv)

variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
  {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
  (P Q : SchemeHomOver t G.hom)

theorem linCombOver_swap (a b : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t Q P a b =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q b a :=
  G.toAnthropicRelativeGroupLaw_commutative t _ _

theorem basisTupleOver_three_swap (i : Fin 9) :
    G.toAnthropicRelativeGroupLaw.basisTupleOver 3 t Q P i =
      G.toAnthropicRelativeGroupLaw.basisTupleOver 3 t P Q (threeBasisSwapIndex i) := by
  fin_cases i <;>
    exact congrArg Subtype.val (G.linCombOver_swap t P Q _ _)

theorem basisDivisorOver_three_swap :
    G.basisDivisorOver 3 t Q P = G.basisDivisorOver 3 t P Q := by
  exact prodKerGraph_eq_of_reindex G.hom
    (G.toAnthropicRelativeGroupLaw.basisTupleOver 3 t Q P)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver 3 t P Q)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver_over 3 t Q P)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver_over 3 t P Q)
    threeBasisSwapIndex (G.basisTupleOver_three_swap t P Q)

theorem IsDrinfeldBasisOver.swap_three
    (h : G.IsDrinfeldBasisOver 3 t P Q) : G.IsDrinfeldBasisOver 3 t Q P := by
  apply (G.isDrinfeldBasisOver_iff 3 t Q P).2
  rw [G.basisDivisorOver_three_swap t P Q]
  exact (G.isDrinfeldBasisOver_iff 3 t P Q).1 h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.swap_three

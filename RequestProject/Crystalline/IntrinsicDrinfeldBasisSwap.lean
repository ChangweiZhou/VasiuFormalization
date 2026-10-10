import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Swapping the two sections of an intrinsic Drinfeld basis

The swap preserves the actual basis divisor by permuting its indexed graphs.
It therefore gives a natural involution of the original represented point
functor. No automorphism of the representing algebra is assumed.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem toAnthropicRelativeGroupLaw_linComb_swap {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom) (a b : ℕ) :
    G.toAnthropicRelativeGroupLaw.linCombOver t Q P a b =
      G.toAnthropicRelativeGroupLaw.linCombOver t P Q b a := by
  apply (schemeHomOverEquivOverHom t G.hom).injective
  change schemeHomOverToOverHom _ = schemeHomOverToOverHom _
  rw [G.toAnthropicRelativeGroupLaw_linComb, G.toAnthropicRelativeGroupLaw_linComb]
  exact _root_.mul_comm _ _

/-- Swapping the two original sections leaves the literal graph-product ideal unchanged. -/
theorem basisDivisorOver_swap (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom) :
    G.basisDivisorOver n t Q P = G.basisDivisorOver n t P Q := by
  classical
  by_cases hn : n = 0
  · subst n
    simp only [basisDivisorOver, RelativeGroupLaw.basisDivisorOver,
      prodKerGraph_zero]
  · letI : NeZero n := ⟨hn⟩
    let σ : Equiv.Perm (Fin (n * n)) :=
      (DrinfeldIndex.pairEquiv (n := n)).symm.trans
        ((Equiv.prodComm (ZMod n) (ZMod n)).trans DrinfeldIndex.pairEquiv)
    let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
    let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
    have hσ (z : ZMod n × ZMod n) :
        σ (DrinfeldIndex.pairEquiv z) = DrinfeldIndex.pairEquiv (z.2, z.1) := by
      simp [σ]
      rfl
    have hsections (i : Fin (n * n)) :
        G.toAnthropicRelativeGroupLaw.basisTupleOver n t Q P i = a (σ i) := by
      let z := (DrinfeldIndex.pairEquiv (n := n)).symm i
      have hz : DrinfeldIndex.pairEquiv z = i :=
        (DrinfeldIndex.pairEquiv (n := n)).apply_symm_apply i
      rw [← hz, hσ]
      simp only [a, RelativeGroupLaw.basisTupleOver,
        DrinfeldIndex.pairEquiv_val_div, DrinfeldIndex.pairEquiv_val_mod]
      exact congrArg (fun s : SchemeHomOver t G.hom => s.1)
        (G.toAnthropicRelativeGroupLaw_linComb_swap t P Q z.1.val z.2.val)
    change prodKerGraph G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n t Q P)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t Q P) =
      prodKerGraph G.hom a ha
    calc
      prodKerGraph G.hom
          (G.toAnthropicRelativeGroupLaw.basisTupleOver n t Q P)
          (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t Q P) =
          prodKerGraph G.hom (fun i => a (σ i)) (fun i => ha (σ i)) := by
        simp only [prodKerGraph_eq_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hg : graphOver G.hom
            (G.toAnthropicRelativeGroupLaw.basisTupleOver n t Q P i)
            (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t Q P i) =
            graphOver G.hom (a (σ i)) (ha (σ i)) := by
          apply pullback.hom_ext
          · simp only [graphOver_fst]
            exact hsections i
          · simp only [graphOver_snd]
        exact congrArg (fun f : T ⟶ pullback G.hom t => f.ker) hg
      _ = _ := prodKerGraph_comp_equiv G.hom σ a ha

/-- The genuine divisor-basis condition is invariant under exchanging its generators. -/
theorem IsDrinfeldBasisOver.swap {n : ℕ} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q) : G.IsDrinfeldBasisOver n t Q P := by
  rw [G.isDrinfeldBasisOver_iff n t Q P, G.basisDivisorOver_swap]
  exact (G.isDrinfeldBasisOver_iff n t P Q).mp h

/-- Swap the actual two sections, retaining their proved intrinsic basis condition. -/
def drinfeldPointSwap (n : ℕ) {T : Type u} [CommRing T] [Algebra R T]
    (x : G.DrinfeldPoints n T) : G.DrinfeldPoints n T :=
  ⟨(x.1.2, x.1.1), x.2.swap G⟩

@[simp] theorem drinfeldPointSwap_first (n : ℕ) {T : Type u}
    [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointSwap n x).1.1 = x.1.2 := rfl

@[simp] theorem drinfeldPointSwap_second (n : ℕ) {T : Type u}
    [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointSwap n x).1.2 = x.1.1 := rfl

@[simp] theorem drinfeldPointSwap_swap (n : ℕ) {T : Type u}
    [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.drinfeldPointSwap n (G.drinfeldPointSwap n x) = x := by
  apply Subtype.ext
  rfl

/-- The swap commutes with the actual pullback of both sections. -/
theorem drinfeldPointSwap_map [IsSeparated G.hom] (n : ℕ)
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    G.drinfeldPointSwap n (G.drinfeldPointMap n φ x) =
      G.drinfeldPointMap n φ (G.drinfeldPointSwap n x) := by
  apply Subtype.ext
  rfl

end VasiuICM.CommGroupSchemeOver

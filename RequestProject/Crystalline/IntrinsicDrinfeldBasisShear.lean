import RequestProject.Crystalline.DrinfeldShearArithmetic
import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # Elementary shears of intrinsic Drinfeld bases over arbitrary test schemes

The finite coefficient permutation reindexes the product of the actual graph
ideals. Torsion of the second generator is deduced from the intrinsic divisor
basis condition. No field assumption or pre-existing sheared basis is used.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- The shear preserves the literal product of graph ideals over any test scheme. -/
theorem basisDivisorOver_shear {n : ℕ} [NeZero n] {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) (k : ℕ) :
    G.basisDivisorOver n t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q =
      G.basisDivisorOver n t P Q := by
  classical
  let σ : Equiv.Perm (Fin (n * n)) :=
    (DrinfeldIndex.pairEquiv (n := n)).symm.trans
      ((DrinfeldIndex.shearEquiv k).trans DrinfeldIndex.pairEquiv)
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hσ (z : ZMod n × ZMod n) :
      σ (DrinfeldIndex.pairEquiv z) =
        DrinfeldIndex.pairEquiv (DrinfeldIndex.shearEquiv k z) := by
    simp [σ]
  have hsections (i : Fin (n * n)) :
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t
          (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q i = a (σ i) := by
    let z := (DrinfeldIndex.pairEquiv (n := n)).symm i
    have hz : DrinfeldIndex.pairEquiv z = i :=
      (DrinfeldIndex.pairEquiv (n := n)).apply_symm_apply i
    rw [← hz, hσ]
    simp only [a, RelativeGroupLaw.basisTupleOver,
      DrinfeldIndex.pairEquiv_val_div, DrinfeldIndex.pairEquiv_val_mod]
    exact congrArg (fun s : SchemeHomOver t G.hom => s.1)
      (G.toAnthropicRelativeGroupLaw_linComb_shear_index t P Q hQ k z)
  change prodKerGraph G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t
        (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q) =
    prodKerGraph G.hom a ha
  calc
    prodKerGraph G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n t
          (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t
          (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q) =
        prodKerGraph G.hom (fun i => a (σ i)) (fun i => ha (σ i)) := by
      simp only [prodKerGraph_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hg : graphOver G.hom
          (G.toAnthropicRelativeGroupLaw.basisTupleOver n t
            (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q i)
          (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t
            (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q i) =
          graphOver G.hom (a (σ i)) (ha (σ i)) := by
        apply pullback.hom_ext
        · simp only [graphOver_fst]
          exact hsections i
        · simp only [graphOver_snd]
      exact congrArg (fun f : T ⟶ pullback G.hom t => f.ker) hg
    _ = _ := prodKerGraph_comp_equiv G.hom σ a ha

/-- Every actual intrinsic basis admits the shear of its two original sections. -/
theorem IsDrinfeldBasisOver.shear [IsSeparated G.hom]
    {n : ℕ} (hn : 2 ≤ n) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q) (k : ℕ) :
    G.IsDrinfeldBasisOver n t
      (G.toAnthropicRelativeGroupLaw.linCombOver t P Q 1 k) Q := by
  letI : NeZero n := ⟨by omega⟩
  have hQ := (h.generators_pow_eq_one G t hn).2
  rw [G.isDrinfeldBasisOver_iff, G.basisDivisorOver_shear t P Q hQ k]
  exact (G.isDrinfeldBasisOver_iff n t P Q).mp h

/-- Shear the actual sections, retaining the proved divisor-basis condition. -/
def drinfeldPointShear [IsSeparated G.hom] {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    G.DrinfeldPoints n T :=
  ⟨(G.toAnthropicRelativeGroupLaw.linCombOver
      (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 k, x.1.2),
    x.2.shear G hn k⟩

@[simp] theorem drinfeldPointShear_first [IsSeparated G.hom]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {T : Type u} [CommRing T] [Algebra R T]
    (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointShear hn k x).1.1 =
      G.toAnthropicRelativeGroupLaw.linCombOver
        (Spec.map (CommRingCat.ofHom (algebraMap R T))) x.1.1 x.1.2 1 k := rfl

@[simp] theorem drinfeldPointShear_second [IsSeparated G.hom]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {T : Type u} [CommRing T] [Algebra R T]
    (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointShear hn k x).1.2 = x.1.2 := rfl

end VasiuICM.CommGroupSchemeOver

import RequestProject.Vasiu.DrinfeldShearSectionArithmetic

/-! Elementary shear invariance of the actual intrinsic graph-divisor basis.
The proof follows the native swap proof through an explicit index permutation. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- The elementary shear permutes the actual indexed graph ideals. -/
theorem basisDivisorOver_shear (n : ℕ) [NeZero n] (k : ℕ) {T : Scheme.{u}}
  (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t G.hom)
  (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
  G.basisDivisorOver n t (G.shearFirstSection t P Q k) Q = G.basisDivisorOver n t P Q := by
  classical
  let σ : Equiv.Perm (Fin (n * n)) :=
    (DrinfeldIndex.pairEquiv (n := n)).symm.trans
      ((shearIndexEquiv n k).trans DrinfeldIndex.pairEquiv)
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hσ (z : ZMod n × ZMod n) :
      σ (DrinfeldIndex.pairEquiv z) = DrinfeldIndex.pairEquiv (z.1, z.2 + k * z.1) := by
    simp [σ]
    rfl
  have hsections (i : Fin (n * n)) :
      G.toAnthropicRelativeGroupLaw.basisTupleOver n t (G.shearFirstSection t P Q k) Q i = a (σ i) := by
    let z := (DrinfeldIndex.pairEquiv (n := n)).symm i
    have hz : DrinfeldIndex.pairEquiv z = i :=
      (DrinfeldIndex.pairEquiv (n := n)).apply_symm_apply i
    rw [← hz, hσ]
    simp only [a, RelativeGroupLaw.basisTupleOver,
      DrinfeldIndex.pairEquiv_val_div, DrinfeldIndex.pairEquiv_val_mod]
    exact congrArg (fun s : SchemeHomOver t G.hom => s.1)
      (G.linComb_shear_mod t P Q k hQ z)
  change prodKerGraph G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t (G.shearFirstSection t P Q k) Q)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t (G.shearFirstSection t P Q k) Q) =
    prodKerGraph G.hom a ha
  calc
    prodKerGraph G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n t (G.shearFirstSection t P Q k) Q)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t (G.shearFirstSection t P Q k) Q) =
        prodKerGraph G.hom (fun i => a (σ i)) (fun i => ha (σ i)) := by
      simp only [prodKerGraph_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hg : graphOver G.hom
          (G.toAnthropicRelativeGroupLaw.basisTupleOver n t (G.shearFirstSection t P Q k) Q i)
          (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t (G.shearFirstSection t P Q k) Q i) =
          graphOver G.hom (a (σ i)) (ha (σ i)) := by
        apply pullback.hom_ext
        · simp only [graphOver_fst]
          exact hsections i
        · simp only [graphOver_snd]
      exact congrArg (fun f : T ⟶ pullback G.hom t => f.ker) hg
    _ = _ := prodKerGraph_comp_equiv G.hom σ a ha

/-- The original divisor-basis condition is preserved, with generator torsion
proved from that basis rather than added as a premise. -/
theorem IsDrinfeldBasisOver.shear [IsSeparated G.hom] {n : ℕ} [NeZero n]
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q)
    (hn : 2 ≤ n) (k : ℕ) :
    G.IsDrinfeldBasisOver n t (G.shearFirstSection t P Q k) Q := by
  have hQ := (h.generators_pow_eq_one G t hn).2
  rw [G.isDrinfeldBasisOver_iff n t (G.shearFirstSection t P Q k) Q,
    G.basisDivisorOver_shear n k t P Q hQ]
  exact (G.isDrinfeldBasisOver_iff n t P Q).mp h

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.basisDivisorOver_shear
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.shear

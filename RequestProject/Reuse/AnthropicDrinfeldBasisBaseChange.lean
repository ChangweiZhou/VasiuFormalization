/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_WeierstrassProjModel_RelativeGroupLaw_basisDivisorOver_comap_mapOnProdOver.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: generalized to the existing carrier, replacing model-specific separatedness by its explicit geometric instance.
-/
import RequestProject.Reuse.AnthropicDrinfeldBasis
import RequestProject.Reuse.AnthropicGraphBaseChange

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

theorem GoodReductionJacobian.RelativeGroupLaw.basisDivisorOver_comap_mapOnProdOver
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [IsSeparated f] (G : RelativeGroupLaw R f) (q : ℕ)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (P Q : SchemeHomOver t f) :
    (G.basisDivisorOver q t P Q).comap (mapOnProdOver f ψ hψ) =
        G.basisDivisorOver q t' (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) ∧
      (G.torsionIdealOver q t).comap (mapOnProdOver f ψ hψ) = G.torsionIdealOver q t' := by
  constructor
  ·
    unfold RelativeGroupLaw.basisDivisorOver
    rw [AlgebraicGeometry.prodKerGraph_comap_mapOnProdOver]
    have key : ∀ i : Fin (q * q), ψ ≫ G.basisTupleOver q t P Q i =
        G.basisTupleOver q t' (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) i := by
      intro i
      unfold RelativeGroupLaw.basisTupleOver RelativeGroupLaw.linCombOver
      rw [← schemeHomOverComp_coe ψ hψ, G.mul_natural, G.nsmul_natural, G.nsmul_natural]
    simp_rw [prodKerGraph_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2; exact key i
  · unfold RelativeGroupLaw.torsionIdealOver
    rw [← Scheme.IdealSheafData.comap_comp, mapOnProdOver_fst]


/-
Copyright 2026 Anthropic, PBC.
Released under Apache-2.0; see RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_WeierstrassProjModel_RelativeGroupLaw_IsDrinfeldBasisOver_exists_comp_fst_schemeKer_eq.lean
at upstream commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: generalized section factorization to any separated relative group carrier; retained the q >= 2 divisor argument.
-/
import RequestProject.Reuse.AnthropicDrinfeldBasis
import Mathlib.Tactic.Linarith

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian

namespace AnthropicBasisKernelAux

theorem prodKerGraph_le {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {r : ℕ} {T : Scheme.{u}} {g : T ⟶ S}
    (a : Fin r → (T ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g) (i : Fin r) :
    prodKerGraph f a ha ≤ (graphOver f (a i) (ha i)).ker := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [ideal_prodKerGraph]
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))

theorem exists_comp_eq_of_comap_le_ker_graphOver {𝒞 S Z : Scheme.{u}} (f : 𝒞 ⟶ S) {T : Scheme.{u}} {g : T ⟶ S}
    (k : Z ⟶ 𝒞) [IsClosedImmersion k] (a : T ⟶ 𝒞) (ha : a ≫ f = g)
    (h : k.ker.comap (pullback.fst f g) ≤ (graphOver f a ha).ker) :
    ∃ p : T ⟶ Z, p ≫ k = a := by
  have H : k.ker ≤ a.ker := by
    have h' := Scheme.IdealSheafData.le_map_iff_comap_le.mpr h
    rwa [Scheme.IdealSheafData.map_ker, graphOver_fst] at h'
  exact ⟨IsClosedImmersion.lift k a H, IsClosedImmersion.lift_fac k a H⟩

end AnthropicBasisKernelAux

open AnthropicBasisKernelAux in

theorem GoodReductionJacobian.RelativeGroupLaw.IsDrinfeldBasisOver.exists_comp_fst_schemeKer_eq
    {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [IsSeparated f] (G : RelativeGroupLaw R f) {q : ℕ} (hq : 2 ≤ q)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {P Q : SchemeHomOver t f}
    (h : G.IsDrinfeldBasisOver q t P Q) :
    (∃ p : T ⟶ G.schemeKer q, p ≫ pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1 = P.1) ∧
      ∃ p : T ⟶ G.schemeKer q, p ≫ pullback.fst (G.schemeNsmul q) (G.one (𝟙 _)).1 = Q.1 := by

  haveI : IsClosedImmersion (G.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
    have : IsClosedImmersion ((G.one (𝟙 (Spec (CommRingCat.of R)))).1 ≫ f) := by
      rw [(G.one (𝟙 _)).2]; infer_instance
    exact IsClosedImmersion.of_comp (g := f) _
  have hq0 : 0 < q := by omega
  have hq1 : 1 < q := by omega
  have hqq : q < q * q := by nlinarith
  have h1q : 1 < q * q := lt_trans hq1 hqq

  let iP : Fin (q * q) := ⟨q, hqq⟩
  let iQ : Fin (q * q) := ⟨1, h1q⟩
  have hP : G.basisTupleOver q t P Q iP = P.1 := by
    show (G.linCombOver t P Q (q / q) (q % q)).1 = P.1
    rw [Nat.div_self hq0, Nat.mod_self]
    show (G.mul t (G.nsmul t 1 P) (G.nsmul t 0 Q)).1 = P.1
    rw [G.nsmul_one_apply, G.nsmul_zero, G.mul_one]
  have hQ : G.basisTupleOver q t P Q iQ = Q.1 := by
    show (G.linCombOver t P Q (1 / q) (1 % q)).1 = Q.1
    rw [Nat.div_eq_of_lt hq1, Nat.mod_eq_of_lt hq1]
    show (G.mul t (G.nsmul t 0 P) (G.nsmul t 1 Q)).1 = Q.1
    rw [G.nsmul_one_apply, G.nsmul_zero, G.one_mul]

  have hle : ∀ i : Fin (q * q),
      (pullback.fst (G.schemeNsmul q) (G.one (𝟙 (Spec (CommRingCat.of R)))).1).ker.comap
          (pullback.fst f t) ≤
        (graphOver f (G.basisTupleOver q t P Q i) (G.basisTupleOver_over q t P Q i)).ker := by
    intro i
    have : G.torsionIdealOver q t = G.basisDivisorOver q t P Q := h.symm
    exact (le_of_eq this).trans (prodKerGraph_le _ _ _ i)
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hp⟩ := exists_comp_eq_of_comap_le_ker_graphOver f _ _ _ (hle iP)
    exact ⟨p, hp.trans hP⟩
  · obtain ⟨p, hp⟩ := exists_comp_eq_of_comap_le_ker_graphOver f _ _ _ (hle iQ)
    exact ⟨p, hp.trans hQ⟩


/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
See RequestProject/Reuse/Anthropic/{LICENSE,NOTICE,ETALE_EXTRACTION.md}.
Adapted from anthropics/fermats-last-theorem, commit
6e837e75355538c7f80bab5b956861e86c4eacc2:
P2M/Sol/S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit.lean
Modified 2026-10-09: the affine neighborhood of the identity section is now
supplied explicitly, replacing the field-specific choice of that neighborhood.
The cancellation argument and previously checked square-zero algebra are reused.
-/
import RequestProject.Reuse.AnthropicMultiplicationQuasiFiniteField

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

/-- Invertibility of the multiplier kills infinitesimal torsion when the
whole identity section lies in one affine open chart. -/
theorem sqZeroKerNTorsionFreeAt_of_isUnit_of_affineUnitNeighborhood
    (G : RelativeGroupLaw R f) (B₁ : CommRingCat.{u}) [Algebra R B₁]
    (ι : Spec B₁ ⟶ A) [IsOpenImmersion ι]
    (hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
    (hιe : Set.range G.kwUnitSection.base ⊆ Set.range ι.base)
    {n : ℕ} (hn : IsUnit (n : R)) :
    KwCommRelGroupLawSqZeroKerNTorsionFreeAt G n := by
  intro R' S' φ hsurj hker t k hk hnk
  letI : Algebra R R' := (Spec.preimage t).hom.toAlgebra
  have htR' : (algebraMap R R' : R →+* R') = (Spec.preimage t).hom := rfl

  have hδ := kw_rglcktfm_kerAlg_nsmul_sub G B₁ ι hιf hιe φ hsurj hker t htR' k hk n
  simp only [kw_rglcktfm_kerAlg_val_eq G B₁ ι hιf hιe φ hsurj hker t htR'
    (kw_rglcktfm_isKerElt_nsmul G φ t hk n) (kw_rglcktfm_isKerElt_one G φ t) hnk,
    sub_self, nsmul_eq_mul] at hδ
  have hun : IsUnit (n : R') := by
    have := hn.map (algebraMap R R'); rwa [map_natCast] at this
  have hkR0 : ∀ b, kwKerAlg G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      = kwKerAlg G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (kw_rglcktfm_isKerElt_one G φ t) b := fun b =>
    sub_eq_zero.mp (hun.mul_left_cancel ((hδ b).symm.trans (mul_zero _).symm))
  refine kw_rglcktfm_eq_of_kerRing_eq G B₁ ι hιe φ hsurj hker t hk
    (kw_rglcktfm_isKerElt_one G φ t) (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  rw [← kw_rglcktfm_kerAlg_apply G B₁ ι hιf hιe φ hsurj hker t htR',
    ← kw_rglcktfm_kerAlg_apply G B₁ ι hιf hιe φ hsurj hker t htR', hkR0]

/-- The explicit affine unit chart removes the donor's field/local-ring
hypothesis from its infinitesimal criterion for multiplication. -/
theorem formallyUnramified_schemeNsmul_of_isUnit_of_affineUnitNeighborhood
    (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (B₁ : CommRingCat.{u}) [Algebra R B₁]
    (ι : Spec B₁ ⟶ A) [IsOpenImmersion ι]
    (hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)))
    (hιe : Set.range G.kwUnitSection.base ⊆ Set.range ι.base)
    (n : ℕ) (hn : IsUnit (n : R)) :
    FormallyUnramified (G.schemeNsmul n) :=
  G.formallyUnramified_schemeNsmul_of_forall_sqZero hcomm n
    (G.sqZeroKerNTorsionFreeAt_of_isUnit_of_affineUnitNeighborhood B₁ ι hιf hιe hn)

end GoodReductionJacobian.RelativeGroupLaw

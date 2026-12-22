import RequestProject.Reuse.GroupAugmentationSquareZeroReadback

-- UNCOMPILED: actual near-identity multiplication, no globally preserved chart assumed.
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
universe u

theorem augmentationSquareZeroPoint_nsmul_readback :
  ∀ (R : Type u) [CommRing R] (G : Scheme.{u})
    (g : G ⟶ Spec (CommRingCat.of R)) (LG : RelativeGroupLaw R g)
    (H : CommRingCat.{u}) [Algebra R H]
    (ι : Spec H ⟶ G) [IsOpenImmersion ι]
    (hιg : ι ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hιe : Set.range LG.kwUnitSection.base ⊆ Set.range ι.base),
    let ε := kwAug LG H ι hιg hιe
    let C := H ⧸ (RingHom.ker ε.toRingHom)^2
    let q : H →ₐ[R] C := Ideal.Quotient.mkₐ R _
    let φ : CommRingCat.of C ⟶ CommRingCat.of R := CommRingCat.ofHom ε.kerSquareLift.toRingHom
    let t := Spec.map (CommRingCat.ofHom (algebraMap R C))
    let k : SchemeHomOver t g :=
      ⟨Spec.map (CommRingCat.ofHom q.toRingHom) ≫ ι,
        (augmentationSquareZeroPoint_diagrams R G g LG H ι hιg hιe).1⟩
    ∃ hk : KwIsKerElt LG φ t k,
      ∀ (hsurj : Function.Surjective φ) (hker : RingHom.ker φ.hom ^ 2 = ⊥)
        (ht : (algebraMap R C : R →+* C) = (Spec.preimage t).hom),
      ∀ m : ℕ,
        (LG.nsmul t m k).1 = k.1 ≫ LG.schemeNsmul m ∧
        ∀ x : RingHom.ker ε.toRingHom,
          kwKerAlg LG H ι hιg hιe φ hsurj hker t ht (LG.nsmul t m k)
            (kw_rglcktfm_isKerElt_nsmul LG φ t hk m) (x : H) = m • q (x : H) := by
  intro R _ G g LG H _ ι _ hιg hιe ε C q φ t k
  obtain ⟨hk, hquot⟩ := augmentationSquareZeroPoint_kernel_readback R G g LG H ι hιg hιe
  refine ⟨hk, ?_⟩
  intro hsurj hker ht m
  constructor
  · exact nsmul_coe_eq_comp_schemeNsmul LG m k
  · intro x
    have h := kw_rglcktfm_kerAlg_nsmul_sub LG H ι hιg hιe
      φ hsurj hker t ht k hk m (x : H)
    have hx : (kwAug LG H ι hιg hιe) (x : H) = 0 := x.property
    rw [kw_rglcktfm_kerAlg_one, hquot hsurj hker ht] at h
    simpa only [kw_rglcktf_trivLift_apply, hx, map_zero, sub_zero] using! h

end GoodReductionJacobian.RelativeGroupLaw

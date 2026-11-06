import RequestProject.Reuse.GroupAugmentationSquareZeroPoint

-- UNCOMPILED: actual kernel point and literal quotient coordinate readback.
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
universe u

theorem augmentationSquareZeroPoint_kernel_readback :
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
      kwKerAlg LG H ι hιg hιe φ hsurj hker t ht k hk = q := by
  intro R _ G g LG H _ ι _ hιg hιe ε C q φ t k
  have htbase : Spec.map φ ≫ t = 𝟙 (Spec (CommRingCat.of R)) := by
    dsimp only [t]
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun r => ε.kerSquareLift.commutes r
  have hk : KwIsKerElt LG φ t k := by
    apply Subtype.ext
    change Spec.map φ ≫ k.1 = (LG.one (Spec.map φ ≫ t)).1
    rw [LG.one_coe_eq_comp_one, htbase, Category.id_comp]
    exact (augmentationSquareZeroPoint_diagrams R G g LG H ι hιg hιe).2
  refine ⟨hk, ?_⟩
  intro hsurj hker ht
  have hr : kwKerRing LG H ι hιe φ hsurj hker t k hk =
      CommRingCat.ofHom q.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    exact kw_rglcktfm_map_kerRing LG H ι hιe φ hsurj hker t k hk
  apply AlgHom.ext
  intro x
  rw [kw_rglcktfm_kerAlg_apply, hr]
  rfl

end GoodReductionJacobian.RelativeGroupLaw

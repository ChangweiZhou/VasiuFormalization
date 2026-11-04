import RequestProject.Reuse.GroupAugmentationSquareZeroNsmul
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
example :
  ∀ (R : Type*) [CommRing R] (G : Scheme)
    (g : G ⟶ Spec (CommRingCat.of R)) (LG : RelativeGroupLaw R g)
    (H : CommRingCat) [Algebra R H]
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
            (kw_rglcktfm_isKerElt_nsmul LG φ t hk m) (x : H) = m • q (x : H) :=
  augmentationSquareZeroPoint_nsmul_readback
end GoodReductionJacobian.RelativeGroupLaw

import RequestProject.Reuse.GroupAugmentationSquareZeroNsmul

-- UNCOMPILED: actual group torsion implies scalar torsion of augmentation cotangent.
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
namespace GoodReductionJacobian.RelativeGroupLaw
universe u

theorem augmentationCotangent_nsmul_eq_zero_of_schemeNsmul_eq_zero :
  ∀ (R : Type u) [CommRing R] (G : Scheme.{u})
    (g : G ⟶ Spec (CommRingCat.of R)) (LG : RelativeGroupLaw R g)
    (H : CommRingCat.{u}) [Algebra R H]
    (ι : Spec H ⟶ G) [IsOpenImmersion ι]
    (hιg : ι ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R H)))
    (hιe : Set.range LG.kwUnitSection.base ⊆ Set.range ι.base),
    let ε := kwAug LG H ι hιg hιe
    ∀ (m : ℕ), LG.schemeNsmul m = g ≫ LG.kwUnitSection →
      ∀ ω : (RingHom.ker ε.toRingHom).Cotangent, m • ω = 0 := by
  intro R _ G g LG H _ ι _ hιg hιe ε m hzero ω
  let K := RingHom.ker ε.toRingHom
  let C := H ⧸ K^2
  let q : H →ₐ[R] C := Ideal.Quotient.mkₐ R _
  let φ : CommRingCat.of C ⟶ CommRingCat.of R := CommRingCat.ofHom ε.kerSquareLift.toRingHom
  let t := Spec.map (CommRingCat.ofHom (algebraMap R C))
  let k : SchemeHomOver t g :=
    ⟨Spec.map (CommRingCat.ofHom q.toRingHom) ≫ ι,
      (augmentationSquareZeroPoint_diagrams R G g LG H ι hιg hιe).1⟩
  have hsurj : Function.Surjective φ := by
    intro r
    exact ⟨algebraMap R C r, ε.kerSquareLift.commutes r⟩
  have hker : RingHom.ker φ.hom ^ 2 = ⊥ := by
    exact (show RingHom.ker ε.kerSquareLift.toRingHom ^ 2 = ⊥ by
      rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square])
  have ht : (algebraMap R C : R →+* C) = (Spec.preimage t).hom := by
    dsimp only [t]
    rw [Spec.preimage_map]
    rfl
  obtain ⟨hk, hread⟩ := augmentationSquareZeroPoint_nsmul_readback R G g LG H ι hιg hιe
  have hn : LG.nsmul t m k = LG.one t := by
    apply Subtype.ext
    rw [nsmul_coe_eq_comp_schemeNsmul, hzero, ← Category.assoc, k.property,
      LG.one_coe_eq_comp_one]
    rfl
  obtain ⟨x, rfl⟩ := K.toCotangent_surjective ω
  have hx : (kwAug LG H ι hιg hιe) (x : H) = 0 := x.property
  have hreadx := (hread hsurj hker ht m).2 x
  have hvan : m • q (x : H) = 0 := by
    have hone : kwKerAlg LG H ι hιg hιe φ hsurj hker t ht (LG.nsmul t m k)
        (kw_rglcktfm_isKerElt_nsmul LG φ t hk m) (x : H) = 0 := by
      simpa only [hn, kw_rglcktfm_kerAlg_one, kw_rglcktf_trivLift_apply,
        hx, map_zero]
    exact hreadx.symm.trans hone
  rw [← map_nsmul]
  apply (K.toCotangent_eq_zero (m • x)).mpr
  apply (Ideal.Quotient.eq_zero_iff_mem).mp
  change q (m • (x : H)) = 0
  rw [map_nsmul]
  exact hvan

end GoodReductionJacobian.RelativeGroupLaw

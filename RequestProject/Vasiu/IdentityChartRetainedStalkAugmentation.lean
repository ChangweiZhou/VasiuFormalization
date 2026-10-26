import RequestProject.Vasiu.FieldBaseOpenCoefficientEquiv
import RequestProject.Vasiu.FieldSectionPointPrime
import RequestProject.Crystalline.AbelianSchemeCore

/-! The ACTUAL chart augmentation and an already retained original stalk
augmentation commute through the explicit Γ(V)→K normalization. No new
stalk augmentation, parameter, or frame is selected. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityChartAugmentation_to_retained_stalk
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    (s : Spec (CommRingCat.of K))
    (U : A.carrier.affineOpens) (V : (Spec (CommRingCat.of K)).affineOpens)
    (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1)
    (hs : s ∈ V.1) (hx : A.one s ∈ U.1) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    ∀ σK : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K,
      RingHom.ker σK.toRingHom =
        IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) →
      ∀ c : Γ(A.carrier,U.1),
        fieldBaseOpenCoefficientEquiv K V.1 (fieldBaseOpen_eq_top_of_mem K V.1 s hs)
          (IdentityChart.augmentationRingHom A.one U V hpre c) =
            σK (A.carrier.presheaf.germ U.1 (A.one s) hx c) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro σK hσK c
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI := A.hom.sectionsAlgebra U.1
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s,hx⟩
  letI := originalSection_stalk_tower A.hom U.1 U.2 (A.one s) hx
  let β := fieldBaseOpenCoefficientEquiv K V.1 (fieldBaseOpen_eq_top_of_mem K V.1 s hs)
  let σV := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hsub : c - (A.hom.appLE V.1 U.1 hUV).hom (σV c) ∈ A.one.ker.ideal U := by
    rw [← IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre]
    change σV (c - algebraMap Γ(Spec (CommRingCat.of K),V.1) Γ(A.carrier,U.1) (σV c)) = 0
    simp
  rw [IdentityChart.sectionIdeal_eq_primeIdealOf A.one U V hpre s hs,
    U.2.primeIdealOf_eq_map_closedPoint] at hsub
  change A.carrier.presheaf.germ U.1 (A.one s) hx
    (c - (A.hom.appLE V.1 U.1 hUV).hom (σV c)) ∈
      IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) at hsub
  have hz : σK (A.carrier.presheaf.germ U.1 (A.one s) hx
      (c - (A.hom.appLE V.1 U.1 hUV).hom (σV c))) = 0 := by
    apply (RingHom.mem_ker (f := σK.toRingHom)).mp
    rw [hσK]
    exact hsub
  have hc : A.carrier.presheaf.germ U.1 (A.one s) hx
      ((A.hom.appLE V.1 U.1 hUV).hom (σV c)) =
      algebraMap K (A.carrier.presheaf.stalk (A.one s)) (β (σV c)) := by
    rw [← fieldBaseOpenCoefficientEquiv_scalar K A.hom U.1 V.1
      (fieldBaseOpen_eq_top_of_mem K V.1 s hs) hUV]
    exact (IsScalarTower.algebraMap_apply K Γ(A.carrier,U.1)
      (A.carrier.presheaf.stalk (A.one s)) (β (σV c))).symm
  rw [map_sub, map_sub, hc, σK.commutes] at hz
  have heq := sub_eq_zero.mp hz
  exact heq.symm

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityChartAugmentation_to_retained_stalk

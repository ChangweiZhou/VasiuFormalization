import RequestProject.Vasiu.HomogeneousCubicChartBasicOpen
import RequestProject.Vasiu.CubicChartCoordinateIdealPullback
import RequestProject.Vasiu.OriginalIdentityComplementFractions
import RequestProject.Vasiu.ClosedImmersionIdealOffImage

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- On ANY affine original open inside the identity complement, the actual
identity ideal is the unit ideal. This uses the actual closed immersion and
its empty inverse image, not reduced-support reasoning. -/
theorem identityIdeal_eq_top_on_identityComplement
    (V : A.carrier.affineOpens) (hVC : V.1 ≤ A.identityComplement) :
    A.one.ker.ideal V = ⊤ := by
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  have hbot : A.one ⁻¹ᵁ V.1 = ⊥ := by
    apply eq_bot_iff.mpr
    intro s hs
    exact (hVC hs) ⟨s,rfl⟩
  haveI := GraphLocalEquation.subsingleton_sections_bot S hbot
  rw [Scheme.Hom.ker_apply,eq_top_iff]
  exact fun a _ => RingHom.mem_ker.mpr (Subsingleton.elim _ _)

/-- The literal X0/X2 coordinate pulls back to a unit on every original
subopen of the complement, for ANY factor of the SAME g into chart2. -/
theorem sameCubicChartTwo_off_identity_coordinate_isUnit
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hpre : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement)
    (V : A.carrier.affineOpens) (hVC : V.1 ≤ A.identityComplement)
    (ψ : V.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)))
    (hψ : ψ ≫ homogeneousCubicChartToScheme F hF 2 = V.1.ι ≫ g) :
    IsUnit (cubicChartOriginalSectionMap V.1 F hF 2 ψ
      (homogeneousCubicChartCoordinate F hF 2 0)) := by
  let q := homogeneousCubicChartCoordinate F hF 2 0
  let a : Γ(V.1.toScheme,⊤) := ψ.appTop
    ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 2))).inv q)
  have hbo : V.1.toScheme.basicOpen a = ⊤ := by
    dsimp only [a]
    rw [← Scheme.preimage_basicOpen_top,basicOpen_eq_of_affine]
    dsimp only [q]
    rw [← homogeneousCubicChartToScheme_preimage_coordinate_open,
      ← Scheme.Hom.comp_preimage,hψ,Scheme.Hom.comp_preimage,hpre]
    apply top_unique
    intro v _
    exact hVC v.property
  have ha : IsUnit a := by
    apply V.1.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ a
    intro v hv
    apply (V.1.toScheme.mem_basicOpen a v hv).mp
    rw [hbo]
    trivial
  exact ha.map (openRestrictionCoefficientIso V.1).hom.hom

/-- Exact off-identity RING IDEAL equality for the SAME chart map. Together
with the actual near-identity calculation this supplies the locality input. -/
theorem sameCubicChartTwo_off_identity_ideal
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hpre : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement)
    (V : A.carrier.affineOpens) (hVC : V.1 ≤ A.identityComplement)
    (ψ : V.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)))
    (hψ : ψ ≫ homogeneousCubicChartToScheme F hF 2 = V.1.ι ≫ g) :
    (homogeneousCubicIdentityChartIdeal F hF).map
      (cubicChartOriginalSectionMap V.1 F hF 2 ψ) = A.one.ker.ideal V := by
  rw [A.identityIdeal_eq_top_on_identityComplement V hVC]
  apply Ideal.eq_top_of_isUnit_mem
    (x := cubicChartOriginalSectionMap V.1 F hF 2 ψ
      (homogeneousCubicChartCoordinate F hF 2 0))
  · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp [homogeneousCubicIdentityChartIdeal]))
  · exact A.sameCubicChartTwo_off_identity_coordinate_isUnit F hF g hpre V hVC ψ hψ

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.sameCubicChartTwo_off_identity_ideal

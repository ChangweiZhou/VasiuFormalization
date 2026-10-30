import RequestProject.Vasiu.NativeCyclicComplementaryComparisonIso
import RequestProject.Vasiu.EpiMultiplicationFactorPointed

/-! The constructed complementary comparison is pointed over the original base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryComparisonIso_pointed :
    (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom ≫
        (projectiveCommGroupScheme W).hom =
      (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.hom ∧
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.one ≫
        (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom =
      (projectiveCommGroupScheme W).one := by
  let q := cyclicComplementaryCompositeHom R0 W d N hd hu A B hb
  have hq := cyclicComplementaryComposite_finiteEtale_surjective R0 W d N hd hu A B hb
  letI : Etale q.left := hq.2.1
  letI : Surjective q.left := hq.2.2
  letI : Epi q.left := Flat.epi_of_flat_of_surjective q.left
  exact (projectiveCommGroupScheme W).epi_multiplication_factor_pointed
    (cyclicComplementaryFinalFamily R0 W d N hd hu A B hb).family.toCommGroupSchemeOver
    q d (cyclicComplementaryComparisonIso R0 W d N hd hu A B hb).hom
    (cyclicComplementaryComparisonIso_projection R0 W d N hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComparisonIso_pointed

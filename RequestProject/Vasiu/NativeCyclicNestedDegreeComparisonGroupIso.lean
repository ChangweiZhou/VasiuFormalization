import RequestProject.Vasiu.NativeCyclicNestedDegreeComparison
import RequestProject.Vasiu.NativeCyclicNestedDegreeCompositeGeometry
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso

/-! The produced nested/direct comparison preserves the existing native
quotient groups by étale source descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
local notation "V" => cyclicNestedDegreeNativeCurve R0 W e d N he hu A B hb
local notation "P" => cyclicNestedDegreeNativeFirst R0 W e d N he hu A B hb
local notation "q₁" => cyclicNestedDegreeFirstHom R0 W e d N he hu A B hb
local notation "q₂" => cyclicNestedDegreeSecondHom R0 W e d N he hd hu A B hb
local notation "q" => cyclicNestedDegreeDirectHom W e d N he hd hu A B hb
local notation "J" => cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb
local notation "D" => cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb

local notation "qc" => cyclicNestedDegreeCompositeHom R0 W e d N he hd hu A B hb
local notation "c" => cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb
local notation "HJ" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (J))
local notation "HD" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (D))

theorem cyclicNestedDegreeComparisonIso_composite_projection :
    (qc).left ≫ Iso.hom (c) = (q).left := by
  rw [cyclicNestedDegreeCompositeHom_left]
  exact cyclicNestedDegreeComparisonIso_projection R0 W e d N he hd hu A B hb

def cyclicNestedDegreeComparisonGroupIso : Grp.mk (HJ).overObj ≅ Grp.mk (HD).overObj := by
  have hq := cyclicNestedDegreeCompositeHom_finiteEtale_surjective R0 W e d N he hd hu A B hb
  letI : Etale (qc).left := hq.2.1
  letI : Surjective (qc).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso (HJ) (HD) qc q c
    (cyclicNestedDegreeComparisonIso_composite_projection R0 W e d N he hd hu A B hb)

theorem cyclicNestedDegreeComparisonGroupIso_hom_left :
    (cyclicNestedDegreeComparisonGroupIso R0 W e d N he hd hu A B hb).hom.hom.hom.left = Iso.hom (c) := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparisonGroupIso_hom_left

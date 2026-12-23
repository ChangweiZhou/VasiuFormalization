import RequestProject.Vasiu.PositiveDiagonalNativeTraceGroupHom
import RequestProject.Vasiu.PositiveDiagonalNativeTracePointReadback
import RequestProject.Vasiu.WeierstrassCubicIntrinsicFieldTorsion

/-! Produced morphism between the ORIGINAL period cubics, with exact native
scalar/generic/origin/group data and global z↦dz readback. Point-kernel and
point-surjectivity below are literal complex-section statements, NOT claims
of finite scheme degree or scheme-theoretic kernel equality. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularHodgePeriod
open StandardModularPeriodWeierstrass WeierstrassCubic
local instance nativePeriodMorphismElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
local instance nativePeriodMorphismIntegral (J : HodgeDomain) :
    IsIntegral (projectiveScheme (model J)) := projectiveScheme_isIntegral (model J)

-- Lean v4.34: generating this structure's auxiliary definitions unfolds `projectiveScheme`
-- of the period cubic and never finishes; keep it folded here.
attribute [local irreducible] VasiuICM.WeierstrassCubic.projectiveScheme in
structure PositiveDiagonalNativePeriodMorphism (J : HodgeDomain) (d : ℕ) (hd : 0 < d) where
  hom : projectiveScheme (model J) ⟶ projectiveScheme (model (positiveDiagonalPeriodHodge J d hd))
  over_base : hom ≫ structureMorphism (model (positiveDiagonalPeriodHodge J d hd)) = structureMorphism (model J)
  generic : nativeTraceGenericPointMap (model J) ≫ hom = positiveDiagonalNativeTraceGenericMap J d hd
  origin : yOriginSection (model J) ≫ hom = yOriginSection (model (positiveDiagonalPeriodHodge J d hd))
  group : IsMonHom (Over.homMk hom over_base : (projectiveCommGroupScheme (model J)).overObj ⟶
    (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj)
  mulByN : ∀ n : ℕ, (projectiveCommGroupScheme (model J)).mulByN n ≫ hom =
    hom ≫ (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).mulByN n
  point : ∀ Q : (model J).toAffine.Point,
    (affinePointToSection (model J) Q).val ≫ hom =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (positiveDiagonalPeriodCurvePointHom J d hd Q)).val

 theorem positiveDiagonalNativePeriodMorphism_nonempty (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    Nonempty (PositiveDiagonalNativePeriodMorphism J d hd) := by
  obtain ⟨g,hover,hgeneric,horigin,hgroup,hn⟩ := exists_positiveDiagonalNativeTraceGroupHom J d hd
  letI : IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme (model J)).overObj ⟶
      (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).overObj) := hgroup
  exact ⟨⟨g,hover,hgeneric,horigin,hgroup,hn,
    positiveDiagonalNativeTrace_point_readback J d hd g hover hgeneric⟩⟩

/-- Only J,d,hd are inputs: all geometric data are constructed by the proved producer. -/
def positiveDiagonalNativePeriodMorphism (J : HodgeDomain) (d : ℕ) (hd : 0 < d) :
    PositiveDiagonalNativePeriodMorphism J d hd :=
  Classical.choice (positiveDiagonalNativePeriodMorphism_nonempty J d hd)

namespace PositiveDiagonalNativePeriodMorphism
variable {J : HodgeDomain} {d : ℕ} {hd : 0 < d}
variable (M : PositiveDiagonalNativePeriodMorphism J d hd)

 theorem uniformization (z : ℂ) :
    (affinePointToSection (model J) (uniformizationAddHom J z)).val ≫ M.hom =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) ((d:ℂ)*z))).val := by
  simpa only [positiveDiagonalPeriodCurvePointHom_uniformization] using! M.point (uniformizationAddHom J z)

 theorem point_kernel (P : (model J).toAffine.Point) :
    (affinePointToSection (model J) P).val ≫ M.hom =
      yOriginSection (model (positiveDiagonalPeriodHodge J d hd)) ↔
    ∃ m : ℤ, P = m • uniformizationAddHom J (1/(d:ℂ)) := by
  rw [M.point]
  constructor
  · intro h
    apply (positiveDiagonalPeriodCurvePointHom_kernel J d hd P).mp
    apply affinePointToSection_injective (model (positiveDiagonalPeriodHodge J d hd))
    apply Subtype.ext
    exact h
  · intro h
    rw [(positiveDiagonalPeriodCurvePointHom_kernel J d hd P).mpr h,affinePointToSection_zero]

 theorem point_surjective (Q : (model (positiveDiagonalPeriodHodge J d hd)).toAffine.Point) :
    ∃ P : (model J).toAffine.Point,
      (affinePointToSection (model J) P).val ≫ M.hom =
        (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd)) Q).val := by
  obtain ⟨P,hP⟩ := positiveDiagonalPeriodCurvePointHom_surjective J d hd Q
  exact ⟨P,by rw [M.point,hP]⟩

/-- The FIRST higher label is divided by d in the source, not the second label. -/
 theorem ordered_first (n : ℕ) (hn : 0 < n) :
    (affinePointToSection (model J) (uniformizationAddHom J (1/((d:ℂ)*(n:ℂ))))).val ≫ M.hom =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd) (1/(n:ℂ)))).val := by
  rw [M.point,positiveDiagonalPeriodCurvePointHom_first J d hd n hn]

/-- Outgoing SECOND label is literally [d] AFTER the quotient image, matching
its existing marked cyclic-quotient convention. -/
 theorem ordered_second (n : ℕ) (hn : 0 < n) :
    ((affinePointToSection (model J)
        (uniformizationAddHom J (period J/((d:ℂ)*(n:ℂ))))).val ≫ M.hom) ≫
      (projectiveCommGroupScheme (model (positiveDiagonalPeriodHodge J d hd))).mulByN d =
      (affinePointToSection (model (positiveDiagonalPeriodHodge J d hd))
        (uniformizationAddHom (positiveDiagonalPeriodHodge J d hd)
          (period (positiveDiagonalPeriodHodge J d hd)/(n:ℂ)))).val := by
  rw [Category.assoc,← M.mulByN d,← Category.assoc,affinePointToSection_mulByN,M.point,
    positiveDiagonalPeriodCurvePointHom_second J d hd n hn]

end PositiveDiagonalNativePeriodMorphism
end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.positiveDiagonalNativePeriodMorphism_nonempty
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.point_kernel
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.point_surjective
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.ordered_first
#print axioms VasiuICM.StandardModularPeriodUniformization.PositiveDiagonalNativePeriodMorphism.ordered_second

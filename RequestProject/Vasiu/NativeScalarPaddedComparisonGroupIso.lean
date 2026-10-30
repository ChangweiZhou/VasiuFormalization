import RequestProject.Vasiu.NativeScalarPaddedVaryingSpanComparison
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso

/-! The actual scalar-padded quotient comparison preserves the original
native group schemes, by finite-etale source descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b) (he' : 2≤e') (hd' : 2≤d') (hb' : 2≤b')
variable (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "M" => e*(3*(d*N))*(b*b)
local notation "M2" => e'*(3*(d'*N))*(b'*b')
local notation "hu2" => nativeScalarPadded_equalProduct_unit
  (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N) (h:=h) (hu:=hu)
local notation "hAB2" => nativeScalarPadded_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (b:=b) (e':=e') (d':=d') (b':=b') (N:=N)
  (h:=h) (A:=A) (B:=B) (hAB:=hAB)
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C
local notation "Q2" => nativeScalarPaddedMiddleHom R0 W e' d' N b' he' hd' hu2 A B hAB2 C'
local notation "F" => nativeScalarPaddedSourceIndexHom W e d N b he A B hAB
local notation "K" => scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N)
  (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0))
local notation "K2" => scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N)
  (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0))


variable (hspan : (scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N)
    (C.val 0 0).val (C.val 1 0).val).map
    (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h))) =
  scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N) (C'.val 0 0).val (C'.val 1 0).val)

def nativeScalarPaddedComparisonIso := Classical.choose
  (nativeScalarPaddedVaryingSpan_exists_comparison R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hspan)
local notation "c" => nativeScalarPaddedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' hspan

theorem nativeScalarPaddedComparisonIso_projection : (Q).left ≫ (c).hom = (Q2).left :=
  (Classical.choose_spec (nativeScalarPaddedVaryingSpan_exists_comparison R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hspan)).1

theorem nativeScalarPaddedComparisonIso_inv_projection : (Q2).left ≫ (c).inv = (Q).left :=
  (Classical.choose_spec (nativeScalarPaddedVaryingSpan_exists_comparison R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' hspan)).2

local notation "hu0" => nativeScalarPadded_level_unit (R:=R) (e*(3*(d*N))) b hu
local notation "h0" => nativeScalarPadded_reduced_basis W (e*(3*(d*N))) b
  (nativeScalarPaddedMiddle_level_bound e d N he) hu A B hAB
local notation "hu02" => nativeScalarPadded_level_unit (R:=R) (e'*(3*(d'*N))) b' hu2
local notation "h02" => nativeScalarPadded_reduced_basis W (e'*(3*(d'*N))) b'
  (nativeScalarPaddedMiddle_level_bound e' d' N he') hu2 A B hAB2
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0
  (nativeScalarPaddedReducedSection W b A) (nativeScalarPaddedReducedSection W b B) h0 C
local notation "J2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu02
  (nativeScalarPaddedReducedSection W b' A) (nativeScalarPaddedReducedSection W b' B) h02 C'
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (J))
local notation "H2" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (J2))

def nativeScalarPaddedComparisonGroupIso : Grp.mk (H).overObj ≅ Grp.mk (H2).overObj := by
  have hq := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e d N b he hd hu A B hAB C
  letI : Etale (Q).left := hq.2.1
  letI : Surjective (Q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso (H) (H2) Q Q2 c
    (nativeScalarPaddedComparisonIso_projection R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' hspan)

theorem nativeScalarPaddedComparisonGroupIso_hom_left :
    (nativeScalarPaddedComparisonGroupIso R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' hspan).hom.hom.hom.left = (c).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedComparisonIso_projection

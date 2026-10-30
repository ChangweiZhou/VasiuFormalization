import RequestProject.Vasiu.NativeScalarPaddedReindexedSpanComparison
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso
import RequestProject.Vasiu.EpiMutualFactorizationIso
import RequestProject.Vasiu.EqualModulusCoefficientSubgroupTransport
import RequestProject.Vasiu.NativeFullBasisMatrixIndexHom
import RequestProject.Vasiu.DrinfeldMatrixPairAddHom
import RequestProject.Vasiu.NativeScalarPaddedEqualProductInput

/-! Scalar-balanced span inclusion produces an actual factorization of
padded native quotients; the second basis and unit are transported from
one original source, rather than supplied independently. -/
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
variable (P : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e*(3*(d*N))*(b*b))))
variable (P' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (e'*(3*(d'*N))*(b'*b'))))
local notation "G" => projectiveCommGroupScheme W
local notation "AP" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P)
local notation "BP" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P)
local notation "AP2" => CommGroupSchemeOver.matrixFirstSection G (𝟙 _) A B (Units.val P')
local notation "BP2" => CommGroupSchemeOver.matrixSecondSection G (𝟙 _) A B (Units.val P')
local notation "hM" => nativeScalarPadded_upper_bound e d N b he
local notation "hM2" => nativeScalarPadded_upper_bound e' d' N b' he'
local notation "hBP" => nativeFullBasis_matrix_basis W M hM A B hAB P
local notation "hBP2" => nativeFullBasis_matrix_basis W M2 hM2 A B hAB2 P'
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu AP BP hBP C
local notation "Q2" => nativeScalarPaddedMiddleHom R0 W e' d' N b' he' hd' hu2 AP2 BP2 hBP2 C'

local notation "hu0" => nativeScalarPadded_level_unit (R:=R) (e*(3*(d*N))) b hu
local notation "h0" => nativeScalarPadded_reduced_basis W (e*(3*(d*N))) b
  (nativeScalarPaddedMiddle_level_bound e d N he) hu AP BP hBP
local notation "hu02" => nativeScalarPadded_level_unit (R:=R) (e'*(3*(d'*N))) b' hu2
local notation "h02" => nativeScalarPadded_reduced_basis W (e'*(3*(d'*N))) b'
  (nativeScalarPaddedMiddle_level_bound e' d' N he') hu2 AP2 BP2 hBP2
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0
  (nativeScalarPaddedReducedSection W b AP) (nativeScalarPaddedReducedSection W b BP) h0 C
local notation "J2" => cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu02
  (nativeScalarPaddedReducedSection W b' AP2) (nativeScalarPaddedReducedSection W b' BP2) h02 C'
local notation "H" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J)
local notation "H2" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family J2)

include hb hb' in
def nativeScalarPaddedReindexedComparisonIso (hspan : AddSubgroup.map (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
      (AddSubgroup.map (DrinfeldMatrixIndex.pairAddHom (Units.val P)) (scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N) (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0)))) =
      AddSubgroup.map (DrinfeldMatrixIndex.pairAddHom (Units.val P')) (scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N) (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0)))) : (J).family.carrier ≅ (J2).family.carrier := by
  exact Classical.choose
    (nativeScalarPaddedReindexedSpan_exists_comparison R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan)
variable (hspan : AddSubgroup.map (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq (N:=N) h)))
      (AddSubgroup.map (DrinfeldMatrixIndex.pairAddHom (Units.val P)) (scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N) (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0)))) =
      AddSubgroup.map (DrinfeldMatrixIndex.pairAddHom (Units.val P')) (scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N) (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0))))

include hspan in
theorem nativeScalarPaddedReindexedComparisonIso_projection : (Q).left ≫ (nativeScalarPaddedReindexedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan).hom = (Q2).left :=
  (Classical.choose_spec (nativeScalarPaddedReindexedSpan_exists_comparison R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan)).1

include hspan in
theorem nativeScalarPaddedReindexedComparisonIso_inv_projection : (Q2).left ≫ (nativeScalarPaddedReindexedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan).inv = (Q).left :=
  (Classical.choose_spec (nativeScalarPaddedReindexedSpan_exists_comparison R0 W e d b e' d' b' N
    he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan)).2


include hspan in
def nativeScalarPaddedReindexedComparisonGroupIso : Grp.mk (H).overObj ≅ Grp.mk (H2).overObj := by
  have hq := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e d N b he hd hu AP BP hBP C
  letI : Etale (Q).left := hq.2.1
  letI : Surjective (Q).left := hq.2.2
  exact (projectiveCommGroupScheme W).etaleQuotientComparisonGroupIso H H2 Q Q2 (nativeScalarPaddedReindexedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan)
    (nativeScalarPaddedReindexedComparisonIso_projection R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan)

theorem nativeScalarPaddedReindexedComparisonGroupIso_hom_left :
    (nativeScalarPaddedReindexedComparisonGroupIso R0 W e d b e' d' b' N
      he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan).hom.hom.hom.left = (nativeScalarPaddedReindexedComparisonIso R0 W e d b e' d' b' N
  he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedReindexedComparisonGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedReindexedComparisonIso_projection

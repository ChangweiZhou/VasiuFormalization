import RequestProject.Vasiu.NativeScalarPaddedReindexedSpanFactor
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
local notation "K" => scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N)
  (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0))
local notation "K2" => scalarPaddedCoefficientSpan (e'*(3*(d'*N))*(b'*b')) e' d' (b'*3*N)
  (ZMod.val (Units.val C' 0 0)) (ZMod.val (Units.val C' 1 0))

include hb hb' in
theorem nativeScalarPaddedReindexedSpan_exists_comparison
    (hspan : ((K).map (DrinfeldMatrixIndex.pairAddHom P.val)).map
      (equalModulusCoefficientMap (Eq.symm (scalarPaddedMiddle_level_eq h))) =
      (K2).map (DrinfeldMatrixIndex.pairAddHom P'.val)) :
    ∃ c : _ ≅ _, (Q).left ≫ c.hom = (Q2).left ∧ (Q2).left ≫ c.inv = (Q).left := by
  have hq := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e d N b he hd hu AP BP hBP C
  have hq2 := nativeScalarPaddedMiddleHom_finiteEtale_surjective R0 W e' d' N b' he' hd' hu2 AP2 BP2 hBP2 C'
  letI : Etale (Q).left := hq.2.1
  letI : Surjective (Q).left := hq.2.2
  letI : Epi (Q).left := Flat.epi_of_flat_of_surjective _
  letI : Etale (Q2).left := hq2.2.1
  letI : Surjective (Q2).left := hq2.2.2
  letI : Epi (Q2).left := Flat.epi_of_flat_of_surjective _
  obtain ⟨f,hf,_⟩ := nativeScalarPaddedReindexedSpan_factor
    R0 W e d b e' d' b' N he hd hb he' hd' hb' h hu A B hAB C C' P P' hspan.le
  have hreverse := equalModulusCoefficientSubgroup_reverse
    (scalarPaddedMiddle_level_eq h) ((K).map (DrinfeldMatrixIndex.pairAddHom P.val))
    ((K2).map (DrinfeldMatrixIndex.pairAddHom P'.val)) hspan
  obtain ⟨g,hg,_⟩ := nativeScalarPaddedReindexedSpan_factor
    R0 W e' d' b' e d b N he' hd' hb' he hd hb h.symm hu2 A B hAB2 C' C P' P hreverse.le
  exact ⟨(epiMutualFactorizationIso _ _ f g hf hg).symm,hf,hg⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedReindexedSpan_exists_comparison

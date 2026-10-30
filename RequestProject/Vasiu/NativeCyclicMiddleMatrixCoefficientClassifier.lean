import RequestProject.Vasiu.NativeCyclicMiddleMatrixCoefficientInput
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput
import RequestProject.Vasiu.OriginalMarkedComparisonMatrixBaseChange
import RequestProject.Vasiu.NativeCyclicCoefficientCurveEqMultiples
import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange

/-! Actual marked-family comparison of higher cyclic quotients under arbitrary
coefficient/source-curve alignment. No marked target comparison is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S] [Algebra R0 R] [Algebra R0 S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (phi : R →ₐ[R0] S)
variable (V : WeierstrassCurve S) [V.IsElliptic] (h : W.map (AlgHom.toRingHom phi)=V)
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (CommRingCat.of S))) (projectiveCommGroupScheme V).hom)
variable (hA : nativeCurveIdentitySectionEquiv (W.map (AlgHom.toRingHom phi)) V h (cyclicCoefficientSection W (AlgHom.toRingHom phi) A)=A')
variable (hB : nativeCurveIdentitySectionEquiv (W.map (AlgHom.toRingHom phi)) V h (cyclicCoefficientSection W (AlgHom.toRingHom phi) B)=B')
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')

local notation "huS" => cyclicCoefficient_level_unit (AlgHom.toRingHom phi) (e*(3*(d*N))) hu

local notation "F0" => nativeCyclicHigherMarkedFamily W e (d*N) he hu A B hb
local notation "FS" => nativeCyclicHigherMarkedFamily V e (d*N) he huS A' B' hb'
local notation "H0" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (F0))
local notation "HS" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family (FS))
local notation "b" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom phi))
local notation "ec" => nativeCyclicHigherCoefficientGroupIso W (AlgHom.toRingHom phi) V h e (d*N) he hu A B A' B' hA hB hb hb'

variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "C3" => Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_right 3 (d*N)) (ZMod 3)) C
local notation "MC" => cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C
local notation "MS" => cyclicMiddleMatrixMarkedSource V e d N he huS A' B' hb' C
local notation "c" => nativeCyclicHigherCoefficientCarrierIso W (AlgHom.toRingHom phi) V h e (d*N) he hu A B A' B' hA hB hb hb'

local notation "cc" => cyclicMiddleMatrixCoefficientCarrierIso W (AlgHom.toRingHom phi) V h e d N he hu A B A' B' hA hB hb hb' C
local notation "hc" => cyclicMiddleMatrixCoefficientCarrierIso_spec W (AlgHom.toRingHom phi) V h e d N he hu A B A' B' hA hB hb hb' C
open OriginalMarkedFamily
include hA hB

theorem cyclicMiddleMatrixCoefficient_classifier :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R0 (MS)).toRingHom) =
      b ≫ Spec.map (CommRingCat.ofHom (classifierAlgHom R0 (MC)).toRingHom) := by
  have hclass := ((classifierAlgHom_eq_iff R0 (MS) ((MC).baseChange (AlgHom.toRingHom phi))).2 ⟨cc,hc⟩).trans
    (classifierAlgHom_baseChange R0 (MC) phi)
  rw [hclass,nativeAlgHomSpec_comp]

theorem cyclicMiddleMatrixCoefficient_projectedFirst :
    (classifierProjectedSection R0 (MS) (cyclicMiddleMatrixFirst V e d N he huS A' B' hb' C)).val =
      b ≫ (classifierProjectedSection R0 (MC) (cyclicMiddleMatrixFirst W e d N he hu A B hb C)).val := by
  have hs := cyclicMiddleMatrixCoefficient_higherFirst W (AlgHom.toRingHom phi) V h e d N he hu A B A' B' hA hB hb hb' C
  exact (classifierProjectedSection_markedIso R0 (MS) ((MC).baseChange (AlgHom.toRingHom phi)) cc hc _ _ hs).trans
    (classifierProjectedSection_baseChange R0 (MC) phi _)

theorem cyclicMiddleMatrixCoefficient_projectedSecond :
    (classifierProjectedSection R0 (MS) (cyclicMiddleMatrixSecond V e d N he huS A' B' hb' C)).val =
      b ≫ (classifierProjectedSection R0 (MC) (cyclicMiddleMatrixSecond W e d N he hu A B hb C)).val := by
  have hs := cyclicMiddleMatrixCoefficient_higherSecond W (AlgHom.toRingHom phi) V h e d N he hu A B A' B' hA hB hb hb' C
  exact (classifierProjectedSection_markedIso R0 (MS) ((MC).baseChange (AlgHom.toRingHom phi)) cc hc _ _ hs).trans
    (classifierProjectedSection_baseChange R0 (MC) phi _)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficient_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficient_projectedFirst
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixCoefficient_projectedSecond

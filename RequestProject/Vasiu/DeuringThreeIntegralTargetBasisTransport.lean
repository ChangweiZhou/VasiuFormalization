import RequestProject.Vasiu.NativeCubicCurveIdentityBasisTransport
import RequestProject.Vasiu.DeuringThreeCandidateDiscriminant

/-! The literal field target of the actual Deuring morphism is exactly the
generic fibre of the retained integral target. Full intrinsic bases transport
through this coefficient equality, with the same native group scheme. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
open DeuringThreeCandidate
variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
variable (a b : R)

theorem deuringTarget_baseChange_eq :
    (targetCurve a b).baseChange K = targetCurve (algebraMap R K a) (algebraMap R K b) := by
  ext <;> simp [targetCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_add, map_mul, map_pow, map_neg, map_ofNat]

theorem deuringTarget_baseChange_isElliptic
    [(targetCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic] :
    ((targetCurve a b).baseChange K).IsElliptic := by
  rw [deuringTarget_baseChange_eq]
  infer_instance

variable [(targetCurve (algebraMap R K a) (algebraMap R K b)).IsElliptic]
  [((targetCurve a b).baseChange K).IsElliptic]

def deuringIntegralTargetSectionEquiv :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme (targetCurve (algebraMap R K a) (algebraMap R K b))).hom ≃
      SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
        (projectiveCommGroupScheme ((targetCurve a b).baseChange K)).hom :=
  nativeCurveIdentitySectionEquiv _ _ (deuringTarget_baseChange_eq (K := K) a b).symm

theorem deuringIntegralTargetSectionEquiv_basis (n : ℕ)
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (targetCurve (algebraMap R K a) (algebraMap R K b))).hom)
    (hb : (projectiveCommGroupScheme (targetCurve (algebraMap R K a) (algebraMap R K b))).IsDrinfeldBasisOver
      n (𝟙 _) P Q) :
    (projectiveCommGroupScheme ((targetCurve a b).baseChange K)).IsDrinfeldBasisOver n (𝟙 _)
      (deuringIntegralTargetSectionEquiv a b P) (deuringIntegralTargetSectionEquiv a b Q) :=
  nativeCurveIdentitySectionEquiv_basis _ _ (deuringTarget_baseChange_eq (K := K) a b).symm n P Q hb

theorem deuringIntegralTargetSectionEquiv_val
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      (projectiveCommGroupScheme (targetCurve (algebraMap R K a) (algebraMap R K b))).hom) :
    (deuringIntegralTargetSectionEquiv a b P).val =
      P.val ≫ eqToHom (congrArg projectiveScheme (deuringTarget_baseChange_eq (K := K) a b).symm) :=
  nativeCurveIdentitySectionEquiv_val _ _ (deuringTarget_baseChange_eq (K := K) a b).symm P

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.deuringTarget_baseChange_eq
#print axioms VasiuICM.WeierstrassCubic.deuringIntegralTargetSectionEquiv_basis
#print axioms VasiuICM.WeierstrassCubic.deuringIntegralTargetSectionEquiv_val

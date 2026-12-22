import RequestProject.Vasiu.UniversalGeometricThreePowerTripleLift
import RequestProject.Vasiu.UniversalPrescribedBasisClassifier

/-! Every supplied actual geometric point of the prescribed r-th refinement
has an upper point with exactly its two generators recovered under [3].
This is stronger than nonemptiness of a fibre over the coefficient scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem exists_prescribedThreePower_adjacent_geometricLift (r : ℕ)
    (u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier))
    (hu : u ≫ (prescribedThreePowerAlgebra R r).baseMap =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))) :
    ∃ v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (prescribedThreePowerAlgebra R (r+1)).carrier),
      v ≫ (prescribedThreePowerAlgebra R (r+1)).baseMap =
        Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)) ∧
      v ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 (prescribedThreePowerAlgebra R (r+1)).first).val =
          u ≫ (prescribedThreePowerAlgebra R r).first.val ∧
      v ≫ ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        _ 3 (prescribedThreePowerAlgebra R (r+1)).second).val =
          u ≫ (prescribedThreePowerAlgebra R r).second.val := by
  let D := prescribedThreePowerAlgebra R r
  let E := prescribedThreePowerAlgebra R (r+1)
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let P₀ := schemeHomOverComp u hu D.first
  let Q₀ := schemeHomOverComp u hu D.second
  have hb : G.IsDrinfeldBasisOver (3^(r+1)) g P₀ Q₀ :=
    D.basis.test_natural G D.baseMap g u hu (3^(r+1)) D.first D.second
  have hp₀ : (G.toAnthropicRelativeGroupLaw.nsmul g (3^r) P₀).val =
      g ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val]
    change (u ≫ D.first.val) ≫ G.mulByN (3^r) = _
    rw [Category.assoc,← G.native_nsmul_val,D.first_lower,← Category.assoc,hu]
  have hq₀ : (G.toAnthropicRelativeGroupLaw.nsmul g (3^r) Q₀).val =
      g ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val]
    change (u ≫ D.second.val) ≫ G.mulByN (3^r) = _
    rw [Category.assoc,← G.native_nsmul_val,D.second_lower,← Category.assoc,hu]
  obtain ⟨P,Q,hb',hP,hQ⟩ := universalGeometric_exists_threePower_triple_lift R K r P₀ Q₀ hb
  have hp : (G.toAnthropicRelativeGroupLaw.nsmul g (3^(r+1)) P).val =
      g ≫ (universalIntrinsicFirst R).val := by
    rw [G.native_nsmul_val,show (3:ℕ)^(r+1)=3*3^r by rw [pow_succ]; ac_rfl,
      G.mulByN_mul,← Category.assoc,← G.native_nsmul_val g 3 P,hP]
    simpa only [G.native_nsmul_val] using! hp₀
  have hq : (G.toAnthropicRelativeGroupLaw.nsmul g (3^(r+1)) Q).val =
      g ≫ (universalIntrinsicSecond R).val := by
    rw [G.native_nsmul_val,show (3:ℕ)^(r+1)=3*3^r by rw [pow_succ]; ac_rfl,
      G.mulByN_mul,← Category.assoc,← G.native_nsmul_val g 3 Q,hQ]
    simpa only [G.native_nsmul_val] using! hq₀
  obtain ⟨v,hv,hvP,hvQ⟩ := exists_prescribedThreePower_point_of_basis R K (r+1) P Q hb' hp hq
  refine ⟨v,hv,?_,?_⟩
  · rw [G.native_nsmul_val,← Category.assoc,hvP,← G.native_nsmul_val g 3 P,hP]
    rfl
  · rw [G.native_nsmul_val,← Category.assoc,hvQ,← G.native_nsmul_val g 3 Q,hQ]
    rfl

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.exists_prescribedThreePower_adjacent_geometricLift

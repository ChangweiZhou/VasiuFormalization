import RequestProject.Vasiu.GeometricDrinfeldTripleLift
import RequestProject.Vasiu.NativeGeometricMultiplicationSectionLift

/-! Every actual full N-basis on an elliptic Weierstrass curve over a geometric
field lifts through [3] to a full 3N-basis when 3 divides N and both integers
are invertible. Actual finite/surjective multiplication supplies the lifts;
no chosen higher basis or rank premise is assumed. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {K : Type u} [Field K] [IsAlgClosed K]

 theorem nativeGeometric_exists_drinfeld_triple_lift
    (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (hdiv : 3 ∣ N)
    (h3 : IsUnit (3 : K)) (hu : IsUnit (N : K))
    (P Q : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver N (𝟙 _) P Q) :
    ∃ A B : SchemeHomOver (𝟙 (Spec (.of K))) (projectiveCommGroupScheme W).hom,
      (projectiveCommGroupScheme W).IsDrinfeldBasisOver (3*N) (𝟙 _) A B ∧
      A.val ≫ (projectiveCommGroupScheme W).mulByN 3 = P.val ∧
      B.val ≫ (projectiveCommGroupScheme W).mulByN 3 = Q.val := by
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveScheme_structure_smoothOfRelativeDimension W
  have hu' : IsUnit ((3*N : ℕ) : K) := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using! h3.mul hu
  letI : Etale (G.torsion N).hom := projectiveCommGroupScheme_torsion_etale W N hu
  letI : Etale (G.torsion 3).hom := projectiveCommGroupScheme_torsion_etale W 3 h3
  letI : Etale (G.torsion (3*N)).hom := projectiveCommGroupScheme_torsion_etale W (3*N) hu'
  letI : IsFinite (G.torsion (3*N)).hom := G.isFinite_torsion_of_isUnit (3*N) hu'
  obtain ⟨A,hA⟩ := nativeMultiplication_exists_section_lift W 3 h3 P
  obtain ⟨B,hB⟩ := nativeMultiplication_exists_section_lift W 3 h3 Q
  have hAP : (schemeHomOverToOverHom A)^3 = schemeHomOverToOverHom P := by
    apply Over.OverMorphism.ext
    rw [G.section_pow_left]
    exact hA
  have hBQ : (schemeHomOverToOverHom B)^3 = schemeHomOverToOverHom Q := by
    apply Over.OverMorphism.ext
    rw [G.section_pow_left]
    exact hB
  exact ⟨A,B,G.geometric_isDrinfeldBasis_of_triple_lifts N hN hdiv P Q A B hb hAP hBQ,hA,hB⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeGeometric_exists_drinfeld_triple_lift

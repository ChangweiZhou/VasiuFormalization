import RequestProject.Vasiu.DeuringThreeGlobalGroupHom
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabels

/-! Opaque native geometric instances for the actual Deuring group schemes.
These isolate instance construction from the final cyclic quotient application. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.DeuringThreeCandidate
open WeierstrassCubic
variable {K : Type u} [Field K] (a b : K) [(sourceCurve a b).IsElliptic]
local instance : (targetCurve a b).IsElliptic := target_isElliptic a b

theorem nativeSourceGroup_separated :
    IsSeparated (projectiveCommGroupScheme (sourceCurve a b)).hom := by
  letI : IsProper (structureMorphism (sourceCurve a b)) := structureMorphism_isProper _
  change IsSeparated (structureMorphism (sourceCurve a b))
  infer_instance

theorem nativeTargetGroup_separated :
    IsSeparated (projectiveCommGroupScheme (targetCurve a b)).hom := by
  letI : IsProper (structureMorphism (targetCurve a b)) := structureMorphism_isProper _
  change IsSeparated (structureMorphism (targetCurve a b))
  infer_instance

theorem nativeSourceGroup_smoothRelativeOne :
    SmoothOfRelativeDimension 1 (projectiveCommGroupScheme (sourceCurve a b)).hom :=
  projectiveScheme_structure_smoothOfRelativeDimension (sourceCurve a b)

theorem nativeSourceGroup_upperTorsion_etale (h3 : IsUnit (3 : K)) (n : ℕ) :
    Etale ((projectiveCommGroupScheme (sourceCurve a b)).torsion (3*3^n)).hom :=
  projectiveCommGroupScheme_torsion_etale (sourceCurve a b) (3*3^n) (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using! h3.mul (h3.pow n))

theorem nativeTargetGroup_lowerTorsion_etale (h3 : IsUnit (3 : K)) (n : ℕ) :
    Etale ((projectiveCommGroupScheme (targetCurve a b)).torsion (3^n)).hom :=
  projectiveCommGroupScheme_torsion_etale (targetCurve a b) (3^n) (by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using! h3.pow n)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.nativeSourceGroup_separated
#print axioms VasiuICM.DeuringThreeCandidate.nativeTargetGroup_separated
#print axioms VasiuICM.DeuringThreeCandidate.nativeSourceGroup_smoothRelativeOne
#print axioms VasiuICM.DeuringThreeCandidate.nativeSourceGroup_upperTorsion_etale
#print axioms VasiuICM.DeuringThreeCandidate.nativeTargetGroup_lowerTorsion_etale

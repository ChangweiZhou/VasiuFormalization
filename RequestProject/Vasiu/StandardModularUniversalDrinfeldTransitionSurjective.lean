import RequestProject.Vasiu.WeierstrassCubicGeometricBasisLifting
import RequestProject.Vasiu.StandardModularUniversalDrinfeldGeometricPoints
import RequestProject.Concrete.LevelModuliGeometricSurjectivity

/-! # Surjectivity of the original genuine level-forgetting transitions

A prescribed geometric lower-level divisor basis lifts to an upper-level
basis under the original section-scaling operation. Representability turns
this into surjectivity of the existing finite étale tower transitions.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The actual forgetful transformation lifts every prescribed geometric
basis, including when the quotient shares primes with the lower level. -/
theorem universalDrinfeldForget_geometric_surjective {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K] :
    Function.Surjective ((universalDrinfeldForget R hij).forget (T := K)) := by
  classical
  let G := WeierstrassCubic.projectiveCommGroupScheme (universalCurve R)
  haveI : IsSeparated G.hom := inferInstanceAs (IsSeparated (universalAbelianScheme R).hom)
  haveI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  haveI : IsFinite (G.torsion j.val).hom :=
    universalAbelianScheme_torsion_isFinite R j.val j.isUnit
  haveI : Etale (G.torsion i.val).hom :=
    universalAbelianScheme_torsion_etale R i.val i.isUnit
  haveI : Etale (G.torsion j.val).hom :=
    universalAbelianScheme_torsion_etale R j.val j.isUnit
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  have hnK : (j.val : K) ≠ 0 := by
    have hu : IsUnit (j.val : K) := by
      simpa only [map_natCast] using! j.isUnit.map (algebraMap (CoordinateRing R) K)
    exact hu.ne_zero
  intro x
  obtain ⟨U, V, hUV, hU, hV⟩ :=
    WeierstrassCubic.exists_geometricDrinfeldBasis_lifting (universalCurve R)
      (algebraMap (CoordinateRing R) K) i.two_le j.two_le hij hnK x.1.1 x.1.2 x.2
  refine ⟨⟨(U, V), hUV⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext hU hV

/-- The original classifying transition is surjective on its scheme carrier. -/
theorem universalDrinfeldTower_transition_surjective {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) : Function.Surjective ((universalDrinfeldTower R).transition hij) := by
  exact LevelModuli.surjective_levelHom_of_geometric
    (universalDrinfeldPackage R i) (universalDrinfeldPackage R j)
    (universalDrinfeldForget R hij)
    (fun K _ _ _ => universalDrinfeldForget_geometric_surjective R hij K)

instance universalDrinfeldTower_transition_surjective_inst {i j : UnitDrinfeldLevel R}
    (hij : i ≤ j) : Surjective ((universalDrinfeldTower R).transition hij) :=
  ⟨universalDrinfeldTower_transition_surjective R hij⟩

/-- All actual level-forgetting transitions are finite étale surjective. -/
theorem universalDrinfeldTower_transition_finite_etale_surjective
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) :
    IsFinite ((universalDrinfeldTower R).transition hij) ∧
      Etale ((universalDrinfeldTower R).transition hij) ∧
      Surjective ((universalDrinfeldTower R).transition hij) :=
  ⟨universalDrinfeldTower_transition_finite R hij,
    universalDrinfeldTower_transition_etale R hij, inferInstance⟩

/-- The existing classifying algebra transition is faithfully flat. -/
theorem universalDrinfeldTower_levelHom_faithfullyFlat
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) :
    (LevelModuli.levelHom (universalDrinfeldPackage R i) (universalDrinfeldPackage R j)
      (universalDrinfeldForget R hij)).toRingHom.FaithfullyFlat := by
  apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
    (LevelModuli.levelHom (universalDrinfeldPackage R i) (universalDrinfeldPackage R j)
      (universalDrinfeldForget R hij)).toRingHom)).mp
  exact ⟨universalDrinfeldTower_transition_flat R hij,
    universalDrinfeldTower_transition_surjective_inst R hij⟩

end VasiuICM.StandardModularUniversalProjectiveCurve

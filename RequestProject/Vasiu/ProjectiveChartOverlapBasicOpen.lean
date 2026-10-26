import RequestProject.Vasiu.ProjectiveChartPolynomialAlgebra
import RequestProject.Vasiu.PushforwardDifferentialLocalization

/-! The actual opposite-chart intersection is the principal open of the
literal polynomial coordinate, with its actual inverse image and original
pushforward differential localization. No overlap identification is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.ProjectiveLine

theorem chartPolynomialRingEquiv_X (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    chartPolynomialRingEquiv K i j hij Polynomial.X =
      Proj.awayToSection (P1Grading K) (Xc i) (chartVar i j) := by
  have hc : (chartEquiv (R := K) i j hij).symm Polynomial.X = chartVar i j := by
    apply (chartEquiv (R := K) i j hij).injective
    rw [RingEquiv.apply_symm_apply, chartEquiv_chartVar]
  change Proj.awayToSection (P1Grading K) (Xc i)
    ((chartEquiv (R := K) i j hij).symm Polynomial.X) = _
  rw [hc]

theorem chart_coordinate_basicOpen (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    (P1Proj K).basicOpen (chartPolynomialRingEquiv K i j hij Polynomial.X) =
      Proj.basicOpen (P1Grading K) (Xc i) ⊓
        Proj.basicOpen (P1Grading K) (Xc j) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos
  let s := Proj.awayToSection (P1Grading K) (Xc i) (chartVar i j)
  have he : HomogeneousLocalization.Away.isLocalizationElem (Xc_mem (R := K) i)
      (Xc_mem (R := K) j) = chartVar (R := K) i j := by
    simp only [HomogeneousLocalization.Away.isLocalizationElem, pow_one]
    rfl
  have hp : hU.fromSpec ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc j) =
      PrimeSpectrum.basicOpen s := by
    rw [← chart_fromSpec K i, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen (P1Grading K) (Xc_mem i) one_pos (Xc_mem j) one_pos,
      he, SpecMap_preimage_basicOpen]
  rw [chartPolynomialRingEquiv_X]
  change (P1Proj K).basicOpen s = U ⊓ _
  rw [← hU.fromSpec_image_basicOpen s, ← hp]
  ext1
  change hU.fromSpec '' (hU.fromSpec ⁻¹'
    (Proj.basicOpen (P1Grading K) (Xc j) : Set (P1Proj K))) =
      (U : Set (P1Proj K)) ∩ (Proj.basicOpen (P1Grading K) (Xc j) : Set (P1Proj K))
  rw [Set.image_preimage_eq_inter_range, hU.range_fromSpec, Set.inter_comm]

theorem preimage_chart_coordinate_basicOpen (K : Type u) [Field K]
    {X : Scheme.{u}} (g : X ⟶ P1Proj K) (i j : Fin 2) (hij : i ≠ j) :
    X.basicOpen (chartPolynomialScalar K g i j hij Polynomial.X) =
      g ⁻¹ᵁ (Proj.basicOpen (P1Grading K) (Xc i) ⊓
        Proj.basicOpen (P1Grading K) (Xc j)) := by
  rw [← chart_coordinate_basicOpen K i j hij, Scheme.preimage_basicOpen]
  rfl

/-- The target-coordinate localization is produced for the ORIGINAL
pushforward Ω; the principal-open equality above identifies its target with
exactly the actual chart overlap. -/
theorem chart_coordinate_pushforwardDifferential_localization
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K) [IsAffineHom g]
    (i j : Fin 2) (hij : i ≠ j) :
    let U := Proj.basicOpen (P1Grading K) (Xc i)
    let a := chartPolynomialRingEquiv K i j hij Polynomial.X
    letI : Module Γ(P1Proj K,U)
        Γ((Scheme.Modules.pushforward g).obj sX.kaehler,(P1Proj K).basicOpen a) :=
      Module.compHom _ ((P1Proj K).presheaf.map
        (homOfLE ((P1Proj K).basicOpen_le a)).op).hom
    IsLocalizedModule (Submonoid.powers a)
      (VasiuICM.originalModuleBasicRestriction
        ((Scheme.Modules.pushforward g).obj sX.kaehler) a) := by
  exact VasiuICM.pushforward_originalDifferentialBasicRestriction_isLocalizedModule
    sX g _ (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos) _

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.chart_coordinate_basicOpen
#print axioms VasiuICM.ProjectiveLine.preimage_chart_coordinate_basicOpen
#print axioms VasiuICM.ProjectiveLine.chart_coordinate_pushforwardDifferential_localization

import RequestProject.Vasiu.ProjectiveLineIntegral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.LinearAlgebra.FreeModule.PID

/-! Whole affine preimages of the two actual projective-line charts are finite
free over the literal polynomial ring, with the scalar map recorded explicitly.
No branch localization, replacement parameter, or freeness premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

def chartPolynomialRingEquiv (K : Type u) [Field K]
    (i j : Fin 2) (hij : i ≠ j) :
    Polynomial K ≃+* Γ(P1Proj K, Proj.basicOpen (P1Grading K) (Xc i)) :=
  (chartEquiv (R := K) i j hij).symm.trans
    (Proj.basicOpenIsoAway (P1Grading K) (Xc i) (Xc_mem i) one_pos).commRingCatIsoToRingEquiv

def chartPolynomialScalar (K : Type u) [Field K] {X : Scheme.{u}}
    (g : X ⟶ P1Proj K) (i j : Fin 2) (hij : i ≠ j) :
    Polynomial K →+* Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) :=
  (g.app (Proj.basicOpen (P1Grading K) (Xc i))).hom.comp
    (chartPolynomialRingEquiv K i j hij).toRingHom

theorem chartPolynomialScalar_X (K : Type u) [Field K] {X : Scheme.{u}}
    (g : X ⟶ P1Proj K) (i j : Fin 2) (hij : i ≠ j) :
    chartPolynomialScalar K g i j hij Polynomial.X =
      g.app (Proj.basicOpen (P1Grading K) (Xc i))
        (Proj.awayToSection (P1Grading K) (Xc i) (chartVar i j)) := by
  have he : (chartEquiv (R := K) i j hij).symm Polynomial.X = chartVar i j := by
    apply (chartEquiv (R := K) i j hij).injective
    rw [RingEquiv.apply_symm_apply, chartEquiv_chartVar]
  change g.app _ (Proj.awayToSection _ _ ((chartEquiv (R := K) i j hij).symm Polynomial.X)) = _
  rw [he]

theorem nonempty_chart_preimage (K : Type u) [Field K] {X : Scheme.{u}}
    (g : X ⟶ P1Proj K) [Surjective g] (i j : Fin 2) (hij : i ≠ j) :
    Nonempty (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  let y : Spec (.of (Polynomial K)) := Classical.choice inferInstance
  let a := Spec.map (chartEquiv (R := K) i j hij).toCommRingCatIso.hom y
  let k := Proj.awayι (P1Grading K) (Xc i) (Xc_mem i) one_pos
  obtain ⟨x, hx⟩ := g.surjective (k a)
  refine ⟨⟨x, ?_⟩⟩
  change g x ∈ Proj.basicOpen (P1Grading K) (Xc i)
  rw [hx, ← Proj.opensRange_awayι (P1Grading K) (Xc i) (Xc_mem i) one_pos]
  exact Set.mem_range_self a

theorem whole_chart_finite_free (K : Type u) [Field K]
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ P1Proj K)
    [IsFinite g] [Surjective g] (i j : Fin 2) (hij : i ≠ j) :
    letI := (chartPolynomialScalar K g i j hij).toAlgebra
    Module.Finite (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) ∧
      Module.Free (Polynomial K) Γ(X, g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) := by
  let U := Proj.basicOpen (P1Grading K) (Xc i)
  let φ := chartPolynomialScalar K g i j hij
  letI := φ.toAlgebra
  letI : IsIntegral (P1Proj K) := p1_isIntegral K
  letI : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isDominant g
  letI : Nonempty (g ⁻¹ᵁ U) := nonempty_chart_preimage K g i j hij
  letI : IsDomain Γ(X, g ⁻¹ᵁ U) := inferInstance
  have hfinite : φ.Finite :=
    (g.finite_app U (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos)).comp
      (RingHom.Finite.of_surjective _ (chartPolynomialRingEquiv K i j hij).surjective)
  letI : Module.Finite (Polynomial K) Γ(X, g ⁻¹ᵁ U) := hfinite
  have hinj : Function.Injective φ :=
    (g.app_injective U).comp (chartPolynomialRingEquiv K i j hij).injective
  letI : Module.IsTorsionFree (Polynomial K) Γ(X, g ⁻¹ᵁ U) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  exact ⟨inferInstance, inferInstance⟩

end VasiuICM.ProjectiveLine

#print axioms VasiuICM.ProjectiveLine.chartPolynomialScalar_X
#print axioms VasiuICM.ProjectiveLine.whole_chart_finite_free

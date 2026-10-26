import RequestProject.Vasiu.ProjectiveChartScalarCompatibility
import RequestProject.Vasiu.StalkProjectiveCoordinate

/-! Literal original structural constants and the SAME coordinate give the
full polynomial-to-stalk square, not only agreement at X. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

theorem structuralSectionMap_stalk (K : Type u) [Field K]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    (X.presheaf.germ U x hx).hom.comp (structuralSectionMap K sX U) =
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom := by
  apply congrArg CommRingCat.Hom.hom
  apply Spec.map_injective
  change Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ sX.appLE ⊤ U (by simp) ≫
    X.presheaf.germ U x hx) = _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Spec.map_preimage]
  have hs := IsAffineOpen.SpecMap_appLE_fromSpec sX
    (isAffineOpen_top (Spec (.of K))) hU (show U ≤ sX ⁻¹ᵁ ⊤ by simp)
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at hs
  rw [hs, ← Category.assoc]
  change hU.fromSpecStalk hx ≫ sX = _
  rw [hU.fromSpecStalk_eq_fromSpecStalk]

theorem chartPolynomial_germ_eq_aeval
    (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    (g : X ⟶ P1Proj K) [IsFinite g] (hg : g ≫ p1Struct K = sX)
    (x : X) (t : X.presheaf.stalk x) (i j : Fin 2) (hij : i ≠ j)
    (hx : x ∈ g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i))
    (hX : X.presheaf.germ (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) x hx
      (chartPolynomialScalar K g i j hij Polynomial.X) = t) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    (X.presheaf.germ (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc i)) x hx).hom.comp
      (chartPolynomialScalar K g i j hij) = (Polynomial.aeval t).toRingHom := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  apply Polynomial.ringHom_ext
  · intro k
    change X.presheaf.germ _ x hx (chartPolynomialScalar K g i j hij (Polynomial.C k)) = _
    rw [chartPolynomialScalar_C K sX g hg]
    have h := RingHom.congr_fun (structuralSectionMap_stalk K sX _
      ((Proj.isAffineOpen_basicOpen (P1Grading K) (Xc i) (Xc_mem i) one_pos).preimage g)
      x hx) k
    exact h.trans (Polynomial.aeval_C t k).symm
  · change X.presheaf.germ _ x hx (chartPolynomialScalar K g i j hij Polynomial.X) =
      Polynomial.aeval t Polynomial.X
    exact hX.trans (Polynomial.aeval_X t).symm

theorem zeroChartPolynomial_stalk_square
    (K : Type u) [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
    (g : X ⟶ P1Proj K) [IsFinite g] (hg : g ≫ p1Struct K = sX)
    (x : X) (t : X.presheaf.stalk x) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    X.fromSpecStalk x ≫ g = genericParameterMap K (X.presheaf.stalk x) t →
    ∃ hx : x ∈ g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0),
      (X.presheaf.germ (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)) x hx).hom.comp
        (chartPolynomialScalar K g 0 1 (by decide)) = (Polynomial.aeval t).toRingHom := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  intro halign
  obtain ⟨hx, hcoord⟩ := RationalExtension.pullback_coordinate_of_stalk_alignment K x t g halign
  refine ⟨hx, chartPolynomial_germ_eq_aeval K sX g hg x t 0 1 (by decide) hx ?_⟩
  rw [chartPolynomialScalar_X]
  exact hcoord

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.structuralSectionMap_stalk
#print axioms VasiuICM.ProjectiveLine.zeroChartPolynomial_stalk_square

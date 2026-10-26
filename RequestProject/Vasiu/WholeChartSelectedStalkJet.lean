import RequestProject.Vasiu.AffineSelectedStalkJet
import RequestProject.Vasiu.WholePolynomialJetArtinian
import RequestProject.Vasiu.StalkProjectiveCoordinate
import RequestProject.Vasiu.FiniteProjectiveChartFree

/-! The selected whole zero-chart jet factor is the SAME supplied stalk jet.
Every map is the actual chart scalar or germ map; no finite stalk assertion. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM
open ProjectiveLine RationalExtension

theorem wholeChart_exists_selected_stalkJet
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) (hxclosed : IsClosed {x})
    (t : X.presheaf.stalk x) (ht : ¬ IsUnit t)
    (g : X ⟶ P1Proj K) [IsFinite g] [Surjective g] (N : ℕ) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
    X.fromSpecStalk x ≫ g = genericParameterMap K (X.presheaf.stalk x) t →
    let U := Proj.basicOpen (P1Grading K) (Xc 0)
    let W := g ⁻¹ᵁ U
    let B := Γ(X, W)
    let J : Ideal B := (Ideal.span {(Polynomial.X : Polynomial K) ^ (N+1)}).map
      (chartPolynomialScalar K g 0 1 (by decide))
    ∃ hx : x ∈ W,
      SelectedJetFactor B (X.presheaf.stalk x) (X.presheaf.germ W x hx).hom
        ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap
          (X.presheaf.germ W x hx).hom) J t N := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  intro halign
  dsimp only
  let U := Proj.basicOpen (P1Grading K) (Xc 0)
  let W := g ⁻¹ᵁ U
  let B := Γ(X, W)
  let φ := chartPolynomialScalar K g 0 1 (by decide)
  let J : Ideal B := (Ideal.span {(Polynomial.X : Polynomial K) ^ (N+1)}).map φ
  have hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  obtain ⟨hx, hcoord⟩ := pullback_coordinate_of_stalk_alignment K x t g halign
  let γ : B →+* X.presheaf.stalk x := (X.presheaf.germ W x hx).hom
  have hγ : γ (φ Polynomial.X) = t := by
    rw [chartPolynomialScalar_X]
    exact hcoord
  have hJ : J.map γ = Ideal.span {t ^ (N+1)} := by
    simp only [J, Ideal.map_map, Ideal.map_span, Set.image_singleton,
      RingHom.comp_apply]
    change Ideal.span {γ (φ (Polynomial.X ^ (N+1)))} = Ideal.span {t ^ (N+1)}
    rw [map_pow, map_pow, hγ]
  letI : Algebra (Polynomial K) B := φ.toAlgebra
  have hff := whole_chart_finite_free K g 0 1 (by decide)
  letI : Module.Finite (Polynomial K) B := hff.1
  letI : Module.Free (Polynomial K) B := hff.2
  letI : IsArtinianRing (B ⧸ J) := wholePolynomialJet_isArtinian K B N
  exact ⟨hx, affine_selected_stalkJet W hW x hx hxclosed t ht N J hJ⟩

end VasiuICM
#print axioms VasiuICM.wholeChart_exists_selected_stalkJet

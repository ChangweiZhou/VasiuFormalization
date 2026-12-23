import RequestProject.Vasiu.ProjectiveOriginStalkParameter

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ProjectiveLine

lemma origin_stalk_maximalIdeal_at (K : Type u) [Field K]
    (y : P1Proj K) (hy : y = origin K)
    (hx : y ∈ Proj.basicOpen (P1Grading K) (Xc 0)) :
    IsLocalRing.maximalIdeal ((P1Proj K).presheaf.stalk y) =
      Ideal.span {((P1Proj K).presheaf.germ
        (Proj.basicOpen (P1Grading K) (Xc 0)) y hx
        (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1)))} := by
  subst y
  exact origin_stalk_maximalIdeal K

end VasiuICM.ProjectiveLine
namespace VasiuICM.RationalExtension
open ProjectiveLine

/-- A literal parameter map sends the target maximal ideal ONTO the original
maximal ideal. The target parameter and its pullback are both constructed,
not supplied as an ideal-map comparison. -/
theorem map_maximalIdeal_of_projective_stalk_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} (x : X)
    [Algebra K (X.presheaf.stalk x)] (t : X.presheaf.stalk x)
    (ht : IsLocalRing.maximalIdeal (X.presheaf.stalk x) = Ideal.span {t})
    (g : X ⟶ P1Proj K)
    (halign : X.fromSpecStalk x ≫ g = genericParameterMap K (X.presheaf.stalk x) t) :
    Ideal.map (g.stalkMap x).hom
      (IsLocalRing.maximalIdeal ((P1Proj K).presheaf.stalk (g x))) =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have htmem : t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [ht]
    exact Ideal.subset_span (Set.mem_singleton t)
  have htunit : ¬ IsUnit t := by
    simpa only [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using! htmem
  have hpoint := image_eq_origin_of_stalk_alignment K x t htunit g halign
  obtain ⟨hx,hcoord⟩ := pullback_coordinate_of_stalk_alignment K x t g halign
  rw [origin_stalk_maximalIdeal_at K (g x) hpoint hx,
    Ideal.map_span,Set.image_singleton]
  have hgerm := g.germ_stalkMap_apply
    (Proj.basicOpen (P1Grading K) (Xc 0)) x hx
    (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))
  rw [hgerm,hcoord,ht]

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.map_maximalIdeal_of_projective_stalk_alignment

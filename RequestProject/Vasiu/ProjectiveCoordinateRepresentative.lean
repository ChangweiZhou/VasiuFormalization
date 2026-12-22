import RequestProject.Vasiu.StalkProjectiveCoordinate

/-! Literal section readback. No multiplication by a unit and
no replacement representative: equality holds on the canonical intersection. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem restrictions_eq_on_inter_of_germs_eq
    {X : Scheme.{u}} [IsIntegral X] (V W : X.Opens) (x : X)
    (hxV : x ∈ V) (hxW : x ∈ W) (a : Γ(X, V)) (b : Γ(X, W))
    (h : X.presheaf.germ V x hxV a = X.presheaf.germ W x hxW b) :
    X.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op a =
      X.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op b := by
  apply germ_injective_of_isIntegral X x (show x ∈ V ⊓ W from ⟨hxV, hxW⟩)
  simpa only [TopCat.Presheaf.germ_res_apply] using! h

open ProjectiveLine in
theorem representative_eq_pullback_coordinate
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) (t : X.presheaf.stalk x)
    (g : X ⟶ P1Proj K) (V : X.Opens) (hxV : x ∈ V)
    (τ : Γ(X, V)) (hτ : X.presheaf.germ V x hxV τ = t) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    X.fromSpecStalk (genericPoint X) ≫ g =
      genericParameterMap K X.functionField (algebraMap (X.presheaf.stalk x) X.functionField t) →
    let W := g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)
    x ∈ W ∧
      X.presheaf.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op τ =
        X.presheaf.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op
          (g.app (Proj.basicOpen (P1Grading K) (Xc 0))
            (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))) := by
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  intro hg
  obtain ⟨hxW, hcoord⟩ := pullback_coordinate_of_original_generic_alignment K sX x t g hg
  refine ⟨hxW, ?_⟩
  exact restrictions_eq_on_inter_of_germs_eq V _ x hxV hxW τ _ (hτ.trans hcoord.symm)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.restrictions_eq_on_inter_of_germs_eq

#print axioms VasiuICM.RationalExtension.representative_eq_pullback_coordinate

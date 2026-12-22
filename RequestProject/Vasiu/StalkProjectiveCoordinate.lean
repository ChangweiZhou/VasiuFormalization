import RequestProject.Vasiu.StalkProjectiveParameterAlignment

/-! Rebuilt literal coordinate readback on the canonical neighborhood
W = g⁻¹ D+(X0). Uses the original Proj.awayToSection and supplied stalk t. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM.RationalExtension

theorem affine_germ_factor
    {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (x : X) (hx : g x ∈ U) :
    Spec.map (g.app U ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx) ≫ hU.fromSpec =
      X.fromSpecStalk x ≫ g := by
  rw [← g.germ_stalkMap U x hx, Spec.map_comp, Category.assoc]
  change Spec.map (g.stalkMap x) ≫ hU.fromSpecStalk hx = _
  rw [hU.fromSpecStalk_eq_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

open ProjectiveLine in
theorem zeroChart_fromSpec (K : Type u) [Field K] :
    Spec.map (Proj.awayToSection (P1Grading K) (Xc 0)) ≫
        Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos =
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).fromSpec := by
  let U := Proj.basicOpen (P1Grading K) (Xc 0)
  let hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  letI : IsAffine U := hU
  letI : IsIso U.toSpecΓ := by
    change IsIso hU.isoSpec.hom
    infer_instance
  apply (cancel_epi U.toSpecΓ).mp
  rw [← Category.assoc, ← Proj.basicOpenToSpec, hU.toSpecΓ_fromSpec]
  rw [← Proj.basicOpenIsoSpec_hom (P1Grading K) (Xc 0) (Xc_mem 0) one_pos,
    Proj.awayι, Iso.hom_inv_id_assoc]

open ProjectiveLine in
theorem pullback_coordinate_of_stalk_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} (x : X)
    [Algebra K (X.presheaf.stalk x)] (t : X.presheaf.stalk x)
    (g : X ⟶ P1Proj K)
    (halign : X.fromSpecStalk x ≫ g = genericParameterMap K (X.presheaf.stalk x) t) :
    ∃ hx : g x ∈ Proj.basicOpen (P1Grading K) (Xc 0),
      X.presheaf.germ (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)) x hx
        (g.app (Proj.basicOpen (P1Grading K) (Xc 0))
          (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))) = t := by
  let U := Proj.basicOpen (P1Grading K) (Xc 0)
  let hU : IsAffineOpen U :=
    Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  let j := Proj.awayι (P1Grading K) (Xc 0) (Xc_mem 0) one_pos
  let φ := CommRingCat.ofHom (genericParameterChartHom K (X.presheaf.stalk x) t)
  have hgx : g x = genericParameterMap K (X.presheaf.stalk x) t
      (IsLocalRing.closedPoint (X.presheaf.stalk x)) := by
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecStalk_closedPoint] using!
      congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ P1Proj K =>
        f (IsLocalRing.closedPoint (X.presheaf.stalk x))) halign
  have hx : g x ∈ U := by
    rw [hgx]
    change j (Spec.map φ (IsLocalRing.closedPoint (X.presheaf.stalk x))) ∈ U
    rw [show U = j.opensRange from (Proj.opensRange_awayι _ _ _ _).symm]
    exact Set.mem_range_self _
  refine ⟨hx, ?_⟩
  have hmorph :
      Spec.map (Proj.awayToSection (P1Grading K) (Xc 0) ≫
        (g.app U ≫ X.presheaf.germ (g ⁻¹ᵁ U) x hx)) ≫ j = Spec.map φ ≫ j := by
    rw [Spec.map_comp, Category.assoc, zeroChart_fromSpec K,
      affine_germ_factor g U hU x hx, halign]
    rfl
  have hr := Spec.map_injective ((cancel_mono j).mp hmorph)
  have he := congrArg (fun f : CommRingCat.of
      (HomogeneousLocalization.Away (P1Grading K) (Xc 0)) ⟶ X.presheaf.stalk x =>
        f.hom (chartVar 0 1)) hr
  exact he.trans (genericParameterChartHom_coordinate K (X.presheaf.stalk x) t)

open ProjectiveLine in
theorem pullback_coordinate_of_original_generic_alignment
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (sX : X ⟶ Spec (.of K)) (x : X) (t : X.presheaf.stalk x)
    (g : X ⟶ P1Proj K) :
    letI : Algebra K X.functionField :=
      (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
    X.fromSpecStalk (genericPoint X) ≫ g =
      genericParameterMap K X.functionField (algebraMap (X.presheaf.stalk x) X.functionField t) →
    ∃ hx : g x ∈ Proj.basicOpen (P1Grading K) (Xc 0),
      X.presheaf.germ (g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 0)) x hx
        (g.app (Proj.basicOpen (P1Grading K) (Xc 0))
          (Proj.awayToSection (P1Grading K) (Xc 0) (chartVar 0 1))) = t := by
  letI : Algebra K (X.presheaf.stalk x) :=
    (Spec.preimage (X.fromSpecStalk x ≫ sX)).hom.toAlgebra
  letI : Algebra K X.functionField :=
    (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ sX)).hom.toAlgebra
  intro hg
  exact pullback_coordinate_of_stalk_alignment K x t g
    (stalk_projectiveParameter_alignment K sX x t g hg)

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.affine_germ_factor

#print axioms VasiuICM.RationalExtension.zeroChart_fromSpec

#print axioms VasiuICM.RationalExtension.pullback_coordinate_of_original_generic_alignment

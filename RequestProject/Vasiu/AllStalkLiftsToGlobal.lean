import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-! Rebuilt all-stalk extension adapter using pinned native rational-map APIs.
Only constructs a global map from actual compatible lifts on EVERY stalk.
Does not produce those lifts, a projective-line chart, or finiteness.
No properness, DVR, or original-parameter hypothesis is silently discharged. -/

universe u
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

variable {X Y S : Scheme.{u}} [IsIntegral X]

lemma generic_restriction_of_stalk (p : X.PartialMap Y) (x : X)
    (hx : x ∈ p.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      p.fromSpecStalkOfMem hx = p.fromFunctionField := by
  have h := (genericPoint_specializes x).mem_open p.domain.2 hx
  have e : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      p.domain.fromSpecStalkOfMem x hx =
      p.domain.fromSpecStalkOfMem (genericPoint X) h := by
    apply (cancel_mono p.domain.ι).mp
    simp [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  change _ ≫ (p.domain.fromSpecStalkOfMem x hx ≫ p.hom) = _
  rw [← Category.assoc, e]
  rfl

/-- The smallest missing extension adapter: compatible lifts on every original
stalk imply a global morphism with the SAME generic morphism η. -/
theorem exists_global_of_all_stalk_lifts
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] [Y.IsSeparated]
    (η : Spec X.functionField ⟶ Y)
    (hη : η ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (hlift : ∀ x : X, ∃ φ : Spec (X.presheaf.stalk x) ⟶ Y,
      φ ≫ sY = X.fromSpecStalk x ≫ sX ∧
      Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ φ = η) :
    ∃ g : X ⟶ Y,
      X.fromSpecStalk (genericPoint X) ≫ g = η := by
  let f : X.RationalMap Y := .ofFunctionField sX sY η hη
  have hf : f.fromFunctionField = η :=
    Scheme.RationalMap.fromFunctionField_ofFunctionField sX sY η hη
  have hdom : f.domain = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨φ, hbase, hgeneric⟩ := hlift x
    let p := Scheme.PartialMap.ofFromSpecStalk sX sY φ hbase
    have hx : x ∈ p.domain :=
      Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY φ hbase
    apply Scheme.RationalMap.mem_domain.mpr
    refine ⟨p, hx, ?_⟩
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [Scheme.RationalMap.fromFunctionField_toRationalMap, hf]
    rw [← generic_restriction_of_stalk p x hx]
    change _ ≫ (Scheme.PartialMap.ofFromSpecStalk sX sY φ hbase).fromSpecStalkOfMem hx = η
    rw [Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk]
    exact hgeneric
  let p := f.toPartialMap
  have hpdom : p.domain = ⊤ := hdom
  letI : IsIso p.domain.ι := by
    rw [hpdom]
    change IsIso X.topIso.hom
    infer_instance
  refine ⟨inv p.domain.ι ≫ p.hom, ?_⟩
  have he : p.fromFunctionField = η := by
    rw [← Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.RationalMap.toRationalMap_toPartialMap]
    exact hf
  have hcomp := p.domain.fromSpecStalkOfMem_ι (genericPoint X)
    ((genericPoint_specializes _).mem_open p.domain.2 p.dense_domain.nonempty.choose_spec)
  rw [← hcomp, Category.assoc, IsIso.hom_inv_id_assoc]
  exact he
end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.exists_global_of_all_stalk_lifts

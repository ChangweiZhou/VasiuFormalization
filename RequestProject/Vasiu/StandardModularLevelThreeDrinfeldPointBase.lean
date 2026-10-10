import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum

/-! # Reading actual Drinfeld points as sections over the identity

This only replaces the spectrum map of the self algebra structure by the
identity. The underlying scheme sections and intrinsic basis are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory NeronModelInfra

universe u

private def pointSectionRebase {S X Y : Scheme.{u}} (p : Y ⟶ S)
    {s t : X ⟶ S} (h : s = t) (P : SchemeHomOver s p) : SchemeHomOver t p :=
  ⟨P.1, P.2.trans h⟩

private theorem pointSectionRebase_val {S X Y : Scheme.{u}} (p : Y ⟶ S)
    {s t : X ⟶ S} (h : s = t) (P : SchemeHomOver s p) :
    (pointSectionRebase p h P).1 = P.1 := rfl

private theorem pointSectionRebase_basis {A : Type u} [CommRing A]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of A))) (n : ℕ)
    {X : Scheme.{u}} {s t : X ⟶ Spec (CommRingCat.of A)} (h : s = t)
    (P Q : SchemeHomOver s G.hom) (hb : G.IsDrinfeldBasisOver n s P Q) :
    G.IsDrinfeldBasisOver n t
      (pointSectionRebase G.hom h P) (pointSectionRebase G.hom h Q) := by
  subst t
  exact hb

private theorem selfSpecMap_eq_id (A : Type u) [CommRing A] :
    Spec.map (CommRingCat.ofHom (algebraMap A A)) =
      𝟙 (Spec (CommRingCat.of A)) := by
  change Spec.map (𝟙 (CommRingCat.of A)) = _
  exact Spec.map_id _

def drinfeldPointBaseSection {A : Type u} [CommRing A]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
    (P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A A))) G.hom) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) G.hom :=
  pointSectionRebase G.hom (selfSpecMap_eq_id A) P

@[simp] theorem drinfeldPointBaseSection_val {A : Type u} [CommRing A]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
    (P : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A A))) G.hom) :
    (drinfeldPointBaseSection.{u} G P).1 = P.1 :=
  pointSectionRebase_val G.hom (selfSpecMap_eq_id A) P

theorem drinfeldPointBaseSection_eq_val {A : Type u} [CommRing A]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) G.hom)
    (Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap A A))) G.hom)
    (h : P = drinfeldPointBaseSection.{u} G Q) : P.1 = Q.1 := by
  subst P
  exact drinfeldPointBaseSection_val.{u} G Q

theorem drinfeldPointBaseBasis {A : Type u} [CommRing A]
    (G : CommGroupSchemeOver (Spec (CommRingCat.of A))) (n : ℕ)
    (b : G.DrinfeldPoints (R := A) n A) :
    G.IsDrinfeldBasisOver n (𝟙 (Spec (CommRingCat.of A)))
      (drinfeldPointBaseSection G b.1.1) (drinfeldPointBaseSection G b.1.2) := by
  exact pointSectionRebase_basis G n (selfSpecMap_eq_id A) b.1.1 b.1.2 b.2

end VasiuICM.StandardModularIntegralLevelThree

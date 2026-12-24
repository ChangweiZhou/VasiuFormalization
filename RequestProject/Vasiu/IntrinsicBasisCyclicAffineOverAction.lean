import RequestProject.Vasiu.IntrinsicBasisCyclicAffineAction

/-! The restricted action is literally over the original base morphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable (n : ℕ) [NeZero n] [Etale (G.torsion n).hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
variable (hP : (schemeHomOverToOverHom P)^n=1)
variable (hQ : (schemeHomOverToOverHom Q)^n=1) (b : ZMod n)

def cyclicCosetTranslationOverAction : Multiplicative (ZMod n) →*
    Aut (Over.mk ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom)) where
  toFun c := Aut.of <| Over.isoMk
    (f := Over.mk ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom))
    (g := Over.mk ((G.cyclicCosetComplement n P Q b).ι ≫ G.hom))
    (G.cyclicCosetTranslationIso n P Q hP hQ b c.toAdd)
    (G.cyclicCosetTranslationMap_over n P Q hP hQ b c.toAdd)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    exact G.cyclicCosetTranslationMap_zero n P Q hP hQ b
  map_mul' c d := by
    apply Aut.ext
    apply Iso.ext
    apply Over.OverMorphism.ext
    change G.cyclicCosetTranslationMap n P Q hP hQ b (c.toAdd+d.toAdd) =
      G.cyclicCosetTranslationMap n P Q hP hQ b d.toAdd ≫
        G.cyclicCosetTranslationMap n P Q hP hQ b c.toAdd
    rw [G.cyclicCosetTranslationMap_add, add_comm]

@[simp] theorem cyclicCosetTranslationOverAction_hom_left
    (c : Multiplicative (ZMod n)) :
    (G.cyclicCosetTranslationOverAction n P Q hP hQ b c).asIso.hom.left =
      G.cyclicCosetTranslationMap n P Q hP hQ b c.toAdd := rfl

#print axioms cyclicCosetTranslationOverAction
end VasiuICM.CommGroupSchemeOver

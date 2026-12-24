import RequestProject.Vasiu.IntrinsicBasisCyclicTranslationAction
import RequestProject.Vasiu.IntrinsicBasisCyclicComplementStable

/-! Restrict the proved native cyclic translations to their actual stable opens. -/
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
variable (hQ : (schemeHomOverToOverHom Q)^n=1)
variable (b : ZMod n)

def cyclicCosetTranslationMap (c : ZMod n) :
    (G.cyclicCosetComplement n P Q b).toScheme ⟶
      (G.cyclicCosetComplement n P Q b).toScheme :=
  (G.cyclicBasisTranslation n P Q hP hQ c).hom.resLE _ _
    (by rw [G.cyclicCosetComplement_translation_stable])

@[reassoc] theorem cyclicCosetTranslationMap_ι (c : ZMod n) :
    G.cyclicCosetTranslationMap n P Q hP hQ b c ≫
      (G.cyclicCosetComplement n P Q b).ι =
        (G.cyclicCosetComplement n P Q b).ι ≫
          (G.cyclicBasisTranslation n P Q hP hQ c).hom :=
  Scheme.Hom.resLE_comp_ι _ _

@[reassoc] theorem cyclicCosetTranslationMap_over (c : ZMod n) :
    G.cyclicCosetTranslationMap n P Q hP hQ b c ≫
      (G.cyclicCosetComplement n P Q b).ι ≫ G.hom =
        (G.cyclicCosetComplement n P Q b).ι ≫ G.hom := by
  rw [G.cyclicCosetTranslationMap_ι_assoc, G.cyclicBasisTranslation_over]

theorem cyclicCosetTranslationMap_zero :
    G.cyclicCosetTranslationMap n P Q hP hQ b 0 = 𝟙 _ := by
  apply (cancel_mono (G.cyclicCosetComplement n P Q b).ι).mp
  rw [G.cyclicCosetTranslationMap_ι, G.cyclicBasisTranslation_zero,
    Category.comp_id, Category.id_comp]

@[reassoc] theorem cyclicCosetTranslationMap_add (c d : ZMod n) :
    G.cyclicCosetTranslationMap n P Q hP hQ b c ≫
      G.cyclicCosetTranslationMap n P Q hP hQ b d =
        G.cyclicCosetTranslationMap n P Q hP hQ b (c+d) := by
  apply (cancel_mono (G.cyclicCosetComplement n P Q b).ι).mp
  rw [Category.assoc, G.cyclicCosetTranslationMap_ι,
    G.cyclicCosetTranslationMap_ι_assoc, G.cyclicCosetTranslationMap_ι,
    G.cyclicBasisTranslation_comp]

def cyclicCosetTranslationIso (c : ZMod n) :
    (G.cyclicCosetComplement n P Q b).toScheme ≅
      (G.cyclicCosetComplement n P Q b).toScheme where
  hom := G.cyclicCosetTranslationMap n P Q hP hQ b c
  inv := G.cyclicCosetTranslationMap n P Q hP hQ b (-c)
  hom_inv_id := by rw [G.cyclicCosetTranslationMap_add, add_neg_cancel,
    G.cyclicCosetTranslationMap_zero]
  inv_hom_id := by rw [G.cyclicCosetTranslationMap_add, neg_add_cancel,
    G.cyclicCosetTranslationMap_zero]

def cyclicCosetTranslationAction : Multiplicative (ZMod n) →*
    Aut (G.cyclicCosetComplement n P Q b).toScheme where
  toFun c := Aut.of (G.cyclicCosetTranslationIso n P Q hP hQ b c.toAdd)
  map_one' := by
    apply Aut.ext
    apply Iso.ext
    exact G.cyclicCosetTranslationMap_zero n P Q hP hQ b
  map_mul' c d := by
    apply Aut.ext
    apply Iso.ext
    change G.cyclicCosetTranslationMap n P Q hP hQ b (c.toAdd+d.toAdd) =
      G.cyclicCosetTranslationMap n P Q hP hQ b d.toAdd ≫
        G.cyclicCosetTranslationMap n P Q hP hQ b c.toAdd
    rw [G.cyclicCosetTranslationMap_add, add_comm]

#print axioms cyclicCosetTranslationMap_over
#print axioms cyclicCosetTranslationAction
end VasiuICM.CommGroupSchemeOver

import RequestProject.Vasiu.IdealPowerGeometricThickening
import Mathlib.RingTheory.AdicCompletion.Algebra

/-! Actual quotient-fibre to completed-base-change morphisms, using eval at
n+1 into the literal R/a^(n+1). No global-section quotient identification. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] (a : Ideal R)

def coefficientCompletedBaseStructure : Spec (.of (AdicCompletion a R)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion a R)))

def coefficientCompletedPowerBaseRestriction (n : ℕ) :
    Spec (.of (R ⧸ a^(n+1))) ⟶ Spec (.of (AdicCompletion a R)) :=
  Spec.map (CommRingCat.ofHom (AdicCompletion.evalₐ a (n+1)).toRingHom)

@[reassoc] theorem coefficientCompletedPowerBaseRestriction_structure (n : ℕ) :
    coefficientCompletedPowerBaseRestriction a n ≫ coefficientCompletedBaseStructure a =
      idealPowerCoefficientStructure a n := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg (fun f : R →+* R ⧸ a^(n+1) => Spec.map (CommRingCat.ofHom f))
  ext r
  exact (AdicCompletion.evalₐ a (n+1)).commutes r

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of R))

abbrev coefficientCompletedFamily := pullback p (coefficientCompletedBaseStructure a)

def coefficientCompletedFamilyPowerRestriction (n : ℕ) :
    idealPowerFamily a p n ⟶ coefficientCompletedFamily a p :=
  pullback.lift (pullback.fst p (idealPowerCoefficientStructure a n))
    (pullback.snd p (idealPowerCoefficientStructure a n) ≫
      coefficientCompletedPowerBaseRestriction a n) (by
        rw [Category.assoc,coefficientCompletedPowerBaseRestriction_structure,pullback.condition])

@[reassoc] theorem coefficientCompletedFamilyPowerRestriction_fst (n : ℕ) :
    coefficientCompletedFamilyPowerRestriction a p n ≫
      pullback.fst p (coefficientCompletedBaseStructure a) =
        pullback.fst p (idealPowerCoefficientStructure a n) := pullback.lift_fst ..

@[reassoc] theorem coefficientCompletedFamilyPowerRestriction_snd (n : ℕ) :
    coefficientCompletedFamilyPowerRestriction a p n ≫
      pullback.snd p (coefficientCompletedBaseStructure a) =
        pullback.snd p (idealPowerCoefficientStructure a n) ≫
          coefficientCompletedPowerBaseRestriction a n := pullback.lift_snd ..

theorem coefficientCompletedFamilyPowerRestriction_original_section (n : ℕ) (b : Γ(X,⊤)) :
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
      ((pullback.fst p (coefficientCompletedBaseStructure a)).appTop.hom b) =
        (pullback.fst p (idealPowerCoefficientStructure a n)).appTop.hom b := by
  have h := congrArg (fun f => f.appTop) (coefficientCompletedFamilyPowerRestriction_fst a p n)
  try dsimp only at h
  rw [Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h b

theorem coefficientCompletedFamilyPowerRestriction_base_section (n : ℕ)
    (d : Γ(Spec (.of (AdicCompletion a R)),⊤)) :
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
      ((pullback.snd p (coefficientCompletedBaseStructure a)).appTop.hom d) =
        (pullback.snd p (idealPowerCoefficientStructure a n)).appTop.hom
          ((coefficientCompletedPowerBaseRestriction a n).appTop.hom d) := by
  have h := congrArg (fun f => f.appTop) (coefficientCompletedFamilyPowerRestriction_snd a p n)
  try dsimp only at h
  rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h d

theorem coefficientCompletedFamilyPowerRestriction_product (n : ℕ)
    (d : Γ(Spec (.of (AdicCompletion a R)),⊤)) (b : Γ(X,⊤)) :
    (coefficientCompletedFamilyPowerRestriction a p n).appTop.hom
      ((pullback.snd p (coefficientCompletedBaseStructure a)).appTop.hom d *
        (pullback.fst p (coefficientCompletedBaseStructure a)).appTop.hom b) =
      (pullback.snd p (idealPowerCoefficientStructure a n)).appTop.hom
        ((coefficientCompletedPowerBaseRestriction a n).appTop.hom d) *
      (pullback.fst p (idealPowerCoefficientStructure a n)).appTop.hom b := by
  rw [map_mul,coefficientCompletedFamilyPowerRestriction_base_section,
    coefficientCompletedFamilyPowerRestriction_original_section]

end VasiuICM
#print axioms VasiuICM.coefficientCompletedFamilyPowerRestriction
#print axioms VasiuICM.coefficientCompletedFamilyPowerRestriction_product

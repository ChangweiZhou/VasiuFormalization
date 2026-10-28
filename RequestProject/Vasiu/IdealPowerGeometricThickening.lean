import RequestProject.Vasiu.IdealPowerCoefficientThickening
import Mathlib.AlgebraicGeometry.Pullbacks

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {A : Type u} [CommRing A] (I : Ideal A)

def idealPowerCoefficientStructure (n : ℕ) :
    Spec (.of (A ⧸ I ^ (n+1))) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n+1))))

@[reassoc] theorem idealPowerCoefficientInclusion_structure {m n : ℕ} (h : m ≤ n) :
    idealPowerCoefficientInclusion I h ≫ idealPowerCoefficientStructure I n =
      idealPowerCoefficientStructure I m := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg
    (fun f : A →+* A ⧸ I ^ (m+1) => Spec.map (CommRingCat.ofHom f))
    (Ideal.Quotient.factor_comp_mk
      (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)))

@[reassoc] theorem idealPowerCoefficientInclusion_comp {l m n : ℕ}
    (h : l ≤ m) (k : m ≤ n) :
    idealPowerCoefficientInclusion I h ≫ idealPowerCoefficientInclusion I k =
      idealPowerCoefficientInclusion I (h.trans k) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg
    (fun f : A ⧸ I ^ (n+1) →+* A ⧸ I ^ (l+1) =>
      Spec.map (CommRingCat.ofHom f))
    (Ideal.Quotient.factor_comp
      (Ideal.pow_le_pow_right (Nat.add_le_add_right k 1))
      (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)))

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of A))

/-- The actual n-th finite thickening of the original family along I. -/
abbrev idealPowerFamily (n : ℕ) : Scheme :=
  pullback p (idealPowerCoefficientStructure I n)

def idealPowerFamilyInclusion {m n : ℕ} (h : m ≤ n) :
    idealPowerFamily I p m ⟶ idealPowerFamily I p n :=
  pullback.lift (pullback.fst p (idealPowerCoefficientStructure I m))
    (pullback.snd p (idealPowerCoefficientStructure I m) ≫
      idealPowerCoefficientInclusion I h) (by
        rw [Category.assoc,idealPowerCoefficientInclusion_structure,pullback.condition])

@[reassoc (attr := simp)] theorem idealPowerFamilyInclusion_fst {m n : ℕ} (h : m ≤ n) :
    idealPowerFamilyInclusion I p h ≫ pullback.fst p (idealPowerCoefficientStructure I n) =
      pullback.fst p (idealPowerCoefficientStructure I m) := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem idealPowerFamilyInclusion_snd {m n : ℕ} (h : m ≤ n) :
    idealPowerFamilyInclusion I p h ≫ pullback.snd p (idealPowerCoefficientStructure I n) =
      pullback.snd p (idealPowerCoefficientStructure I m) ≫
        idealPowerCoefficientInclusion I h := pullback.lift_snd ..

theorem idealPowerFamilyInclusion_isPullback {m n : ℕ} (h : m ≤ n) :
    IsPullback (idealPowerFamilyInclusion I p h)
      (pullback.snd p (idealPowerCoefficientStructure I m))
      (pullback.snd p (idealPowerCoefficientStructure I n))
      (idealPowerCoefficientInclusion I h) := by
  have H : IsPullback
      (idealPowerFamilyInclusion I p h ≫
        pullback.fst p (idealPowerCoefficientStructure I n))
      (pullback.snd p (idealPowerCoefficientStructure I m))
      p (idealPowerCoefficientInclusion I h ≫ idealPowerCoefficientStructure I n) := by
    rw [idealPowerFamilyInclusion_fst,idealPowerCoefficientInclusion_structure]
    exact IsPullback.of_hasPullback p (idealPowerCoefficientStructure I m)
  exact H.of_right (idealPowerFamilyInclusion_snd I p h)
    (IsPullback.of_hasPullback p (idealPowerCoefficientStructure I n))

instance idealPowerFamilyInclusion_isClosedImmersion {m n : ℕ} (h : m ≤ n) :
    IsClosedImmersion (idealPowerFamilyInclusion I p h) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (idealPowerFamilyInclusion_isPullback I p h).flip inferInstance

instance idealPowerFamilyInclusion_surjective {m n : ℕ} (h : m ≤ n) :
    Surjective (idealPowerFamilyInclusion I p h) :=
  MorphismProperty.of_isPullback (P := @Surjective)
    (idealPowerFamilyInclusion_isPullback I p h).flip inferInstance

@[reassoc] theorem idealPowerFamilyInclusion_comp {l m n : ℕ}
    (h : l ≤ m) (k : m ≤ n) :
    idealPowerFamilyInclusion I p h ≫ idealPowerFamilyInclusion I p k =
      idealPowerFamilyInclusion I p (h.trans k) := by
  apply pullback.hom_ext
  · simp only [Category.assoc,idealPowerFamilyInclusion_fst]
  · simp only [Category.assoc,idealPowerFamilyInclusion_snd,
      idealPowerFamilyInclusion_snd_assoc,idealPowerCoefficientInclusion_comp]

end VasiuICM
#print axioms VasiuICM.idealPowerFamilyInclusion_surjective

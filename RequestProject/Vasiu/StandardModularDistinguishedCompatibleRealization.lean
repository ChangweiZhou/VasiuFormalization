import RequestProject.Vasiu.StandardModularDistinguishedCompatibleFiniteEtaleTower
import RequestProject.Vasiu.StandardModularDistinguishedCompatibleLimit
import RequestProject.Conditional.AffineTowerLimitFaithfullyFlat

/-! # The original compatible-fibre limit is a flat surjective realization

The already constructed inverse limit is retained. Its projections form a
limit cone over the original coefficient base, and the existing affine-tower
theorems prove flatness and surjectivity without either property as an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite

namespace VasiuICM.StandardModularDistinguishedCompatible
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The existing limit and its original projections as a cone over the coefficient base. -/
def limitOverCone : Cone (finiteEtaleTower R).overDiagram where
  pt := Over.mk (limitStruct R)
  π :=
    { app := fun i => Over.homMk (proj R i.unop) (proj_struct R i.unop)
      naturality := by
        intro i j f
        apply Over.OverMorphism.ext
        change (𝟙 (inverseLimit R)) ≫ proj R j.unop =
          proj R i.unop ≫ transition R (leOfHom f.unop)
        rw [Category.id_comp, proj_transition] }

/-- Forgetting the base gives precisely the already proved limit cone. -/
def limitOverConeIsLimit : IsLimit (limitOverCone R) := by
  apply isLimitOfReflects (Over.forget (Spec (CommRingCat.of (CoordinateRing R))))
  change IsLimit (limit.cone (diagram R))
  exact limit.isLimit (diagram R)

/-- The actual inverse limit realizes the actual tower; flatness and surjectivity are proved. -/
def realization : ProEtale.ProEtaleRealization (finiteEtaleTower R) where
  cone := limitOverCone R
  isLimit := limitOverConeIsLimit R
  cover_surjective :=
    (finiteEtaleTower R).limit_hom_surjective (limitOverCone R) (limitOverConeIsLimit R)
  cover_flat :=
    (finiteEtaleTower R).limit_hom_flat (limitOverCone R) (limitOverConeIsLimit R)

@[simp] theorem realization_carrier : (realization R).carrier = inverseLimit R := rfl

@[simp] theorem realization_structureMorphism :
    (realization R).structureMorphism = limitStruct R := rfl

@[simp] theorem realization_proj (i : Level R) : (realization R).proj i = proj R i := rfl

/-- Every projection from the original compatible-fibre limit is flat and surjective. -/
theorem proj_flat_and_surjective (i : Level R) : Flat (proj R i) ∧ Surjective (proj R i) :=
  (finiteEtaleTower R).flat_and_surjective_π
    (c := limit.cone (diagram R)) (limit.isLimit (diagram R)) i

instance limitStruct_flat : Flat (limitStruct R) := (realization R).cover_flat

instance limitStruct_surjective : Surjective (limitStruct R) := (realization R).cover_surjective

/-- Concrete pro-etale cover data on the already constructed original inverse limit. -/
def limitProEtaleCoverData : ProEtale.VasiuProEtaleCoverData (limitStruct R) where
  tower := finiteEtaleTower R
  realization := realization R
  iso := Iso.refl _
  iso_hom_structureMorphism := Category.id_comp _

theorem limitStruct_proEtaleCover : ProEtale.IsVasiuProEtaleCover (limitStruct R) :=
  ⟨limitProEtaleCoverData R⟩

end VasiuICM.StandardModularDistinguishedCompatible

#check VasiuICM.StandardModularDistinguishedCompatible.realization
#check VasiuICM.StandardModularDistinguishedCompatible.proj_flat_and_surjective
#check VasiuICM.StandardModularDistinguishedCompatible.limitStruct_proEtaleCover

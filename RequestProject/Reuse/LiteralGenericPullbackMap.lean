import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual pullback functorial maps and their squares. Specializing g to
Spec.map(algebraMap O (FractionRing O)) gives exactly the original genericFibreMap
body, unfolded; no replacement generic object is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.LiteralGenericGluing
universe u
variable {S T X Y Z : Scheme.{u}} (g : T ⟶ S)

def mapOver (fX : X ⟶ S) (fY : Y ⟶ S) (j : X ⟶ Y)
    (hj : j ≫ fY = fX) : pullback fX g ⟶ pullback fY g :=
  pullback.lift (pullback.fst fX g ≫ j) (pullback.snd fX g) (by
    rw [Category.assoc, hj]
    exact pullback.condition)

@[reassoc (attr := simp)] theorem mapOver_fst
    (fX : X ⟶ S) (fY : Y ⟶ S) (j : X ⟶ Y) (hj : j ≫ fY = fX) :
    mapOver g fX fY j hj ≫ pullback.fst fY g = pullback.fst fX g ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem mapOver_snd
    (fX : X ⟶ S) (fY : Y ⟶ S) (j : X ⟶ Y) (hj : j ≫ fY = fX) :
    mapOver g fX fY j hj ≫ pullback.snd fY g = pullback.snd fX g :=
  pullback.lift_snd _ _ _

theorem mapOver_comp (fX : X ⟶ S) (fY : Y ⟶ S) (fZ : Z ⟶ S)
    (j : X ⟶ Y) (k : Y ⟶ Z) (hj : j ≫ fY = fX) (hk : k ≫ fZ = fY) :
    mapOver g fX fY j hj ≫ mapOver g fY fZ k hk =
      mapOver g fX fZ (j ≫ k) (by rw [Category.assoc, hk, hj]) := by
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- Pulling an open chart back to the actual generic fibre supplies the
canonical map to the actual generic fibre of that chart. -/
def coverLift (fY : Y ⟶ S) (j : X ⟶ Y) :
    pullback (pullback.fst fY g) j ⟶ pullback (j ≫ fY) g :=
  pullback.lift (pullback.snd (pullback.fst fY g) j)
    (pullback.fst (pullback.fst fY g) j ≫ pullback.snd fY g) (by
      rw [← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition]
      simp only [Category.assoc])

@[reassoc (attr := simp)] theorem coverLift_fst (fY : Y ⟶ S) (j : X ⟶ Y) :
    coverLift g fY j ≫ pullback.fst (j ≫ fY) g =
      pullback.snd (pullback.fst fY g) j := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem coverLift_mapOver (fY : Y ⟶ S) (j : X ⟶ Y) :
    coverLift g fY j ≫ mapOver g (j ≫ fY) fY j rfl =
      pullback.fst (pullback.fst fY g) j := by
  apply pullback.hom_ext
  · simp only [Category.assoc, mapOver_fst, coverLift_fst_assoc]
    exact pullback.condition.symm
  · simp [coverLift, Category.assoc]

end VasiuICM.LiteralGenericGluing
#print axioms VasiuICM.LiteralGenericGluing.mapOver_comp
#print axioms VasiuICM.LiteralGenericGluing.coverLift_mapOver

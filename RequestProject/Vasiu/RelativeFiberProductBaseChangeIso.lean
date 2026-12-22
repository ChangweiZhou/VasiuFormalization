import Mathlib.AlgebraicGeometry.Pullbacks

/-! The actual mixed relative fibre product commutes with base change,
with both structural projection readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X Y S T : Scheme.{u}} (p : X ⟶ S) (q : Y ⟶ S) (f : T ⟶ S)

def relativeFiberProductBaseChangeLeft :
    pullback (pullback.fst p q ≫ p) f ⟶ pullback p f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p q) (pullback.snd _ _)
    (by simpa only [Category.assoc] using! pullback.condition (f := pullback.fst p q ≫ p) (g := f))

def relativeFiberProductBaseChangeRight :
    pullback (pullback.fst p q ≫ p) f ⟶ pullback q f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd p q) (pullback.snd _ _) (by
    rw [Category.assoc,← pullback.condition (f := p) (g := q),← Category.assoc]
    simpa only [Category.assoc] using!
      (pullback.condition (f := pullback.fst p q ≫ p) (g := f)))

def relativeFiberProductBaseChangeHom :
    pullback (pullback.fst p q ≫ p) f ⟶
      pullback (pullback.snd p f) (pullback.snd q f) :=
  pullback.lift (relativeFiberProductBaseChangeLeft p q f)
    (relativeFiberProductBaseChangeRight p q f)
    (by simp [relativeFiberProductBaseChangeLeft,relativeFiberProductBaseChangeRight])

def relativeFiberProductBaseChangeInvPair :
    pullback (pullback.snd p f) (pullback.snd q f) ⟶ pullback p q :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p f)
    (pullback.snd _ _ ≫ pullback.fst q f) (by
      simp only [Category.assoc]
      rw [pullback.condition (f := p) (g := f),← Category.assoc,pullback.condition,
        Category.assoc,← pullback.condition (f := q) (g := f)])

def relativeFiberProductBaseChangeInv :
    pullback (pullback.snd p f) (pullback.snd q f) ⟶
      pullback (pullback.fst p q ≫ p) f :=
  pullback.lift (relativeFiberProductBaseChangeInvPair p q f)
    (pullback.fst _ _ ≫ pullback.snd p f) (by
      dsimp only [relativeFiberProductBaseChangeInvPair]
      rw [← Category.assoc,pullback.lift_fst,Category.assoc,
        pullback.condition,← Category.assoc])

def relativeFiberProductBaseChangeIso :
    pullback (pullback.fst p q ≫ p) f ≅
      pullback (pullback.snd p f) (pullback.snd q f) where
  hom := relativeFiberProductBaseChangeHom p q f
  inv := relativeFiberProductBaseChangeInv p q f
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [relativeFiberProductBaseChangeHom,relativeFiberProductBaseChangeInv,
          relativeFiberProductBaseChangeInvPair,relativeFiberProductBaseChangeLeft,
          relativeFiberProductBaseChangeRight,Category.assoc]
    · simp [relativeFiberProductBaseChangeHom,relativeFiberProductBaseChangeInv,
        relativeFiberProductBaseChangeLeft,Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [relativeFiberProductBaseChangeHom,relativeFiberProductBaseChangeInv,
          relativeFiberProductBaseChangeInvPair,relativeFiberProductBaseChangeLeft,Category.assoc]
    · apply pullback.hom_ext
      · simp [relativeFiberProductBaseChangeHom,relativeFiberProductBaseChangeInv,
          relativeFiberProductBaseChangeInvPair,relativeFiberProductBaseChangeRight,Category.assoc]
      · simp [relativeFiberProductBaseChangeHom,relativeFiberProductBaseChangeInv,
          relativeFiberProductBaseChangeRight,Category.assoc,pullback.condition]

@[reassoc]
theorem relativeFiberProductBaseChangeIso_hom_fst :
    (relativeFiberProductBaseChangeIso p q f).hom ≫ pullback.fst _ _ =
      relativeFiberProductBaseChangeLeft p q f := by
  simp [relativeFiberProductBaseChangeIso,relativeFiberProductBaseChangeHom]

@[reassoc]
theorem relativeFiberProductBaseChangeIso_hom_snd :
    (relativeFiberProductBaseChangeIso p q f).hom ≫ pullback.snd _ _ =
      relativeFiberProductBaseChangeRight p q f := by
  simp [relativeFiberProductBaseChangeIso,relativeFiberProductBaseChangeHom]

end VasiuICM
#print axioms VasiuICM.relativeFiberProductBaseChangeIso
#print axioms VasiuICM.relativeFiberProductBaseChangeIso_hom_fst
#print axioms VasiuICM.relativeFiberProductBaseChangeIso_hom_snd

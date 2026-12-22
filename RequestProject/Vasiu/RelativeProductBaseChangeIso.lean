import Mathlib.AlgebraicGeometry.Pullbacks

/-! Canonical product/base-change comparison, with both literal projections.
No comparison isomorphism or group operation is supplied. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S T : Scheme.{u}} (p : X ⟶ S) (f : T ⟶ S)

def relativeProductBaseChangeLeft :
    pullback (pullback.fst p p ≫ p) f ⟶ pullback p f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p p) (pullback.snd _ _)
    (by simpa only [Category.assoc] using! pullback.condition (f := pullback.fst p p ≫ p) (g := f))

def relativeProductBaseChangeRight :
    pullback (pullback.fst p p ≫ p) f ⟶ pullback p f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd p p) (pullback.snd _ _) (by
    rw [Category.assoc,← pullback.condition (f := p) (g := p),← Category.assoc]
    simpa only [Category.assoc] using!
      (pullback.condition (f := pullback.fst p p ≫ p) (g := f)))

def relativeProductBaseChangeHom :
    pullback (pullback.fst p p ≫ p) f ⟶
      pullback (pullback.snd p f) (pullback.snd p f) :=
  pullback.lift (relativeProductBaseChangeLeft p f) (relativeProductBaseChangeRight p f)
    (by simp [relativeProductBaseChangeLeft,relativeProductBaseChangeRight])

def relativeProductBaseChangeInvPair :
    pullback (pullback.snd p f) (pullback.snd p f) ⟶ pullback p p :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst p f)
    (pullback.snd _ _ ≫ pullback.fst p f) (by
      simp only [Category.assoc]
      rw [pullback.condition (f := p) (g := f),← Category.assoc,pullback.condition,
        Category.assoc,← pullback.condition (f := p) (g := f)])

def relativeProductBaseChangeInv :
    pullback (pullback.snd p f) (pullback.snd p f) ⟶
      pullback (pullback.fst p p ≫ p) f :=
  pullback.lift (relativeProductBaseChangeInvPair p f)
    (pullback.fst _ _ ≫ pullback.snd p f) (by
      dsimp only [relativeProductBaseChangeInvPair]
      rw [← Category.assoc,pullback.lift_fst,Category.assoc,
        pullback.condition,← Category.assoc])

def relativeProductBaseChangeIso :
    pullback (pullback.fst p p ≫ p) f ≅
      pullback (pullback.snd p f) (pullback.snd p f) where
  hom := relativeProductBaseChangeHom p f
  inv := relativeProductBaseChangeInv p f
  hom_inv_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [relativeProductBaseChangeHom,relativeProductBaseChangeInv,
          relativeProductBaseChangeInvPair,relativeProductBaseChangeLeft,
          relativeProductBaseChangeRight,Category.assoc]
    · simp [relativeProductBaseChangeHom,relativeProductBaseChangeInv,
        relativeProductBaseChangeLeft,Category.assoc]
  inv_hom_id := by
    apply pullback.hom_ext
    · apply pullback.hom_ext <;>
        simp [relativeProductBaseChangeHom,relativeProductBaseChangeInv,
          relativeProductBaseChangeInvPair,relativeProductBaseChangeLeft,Category.assoc]
    · apply pullback.hom_ext
      · simp [relativeProductBaseChangeHom,relativeProductBaseChangeInv,
          relativeProductBaseChangeInvPair,relativeProductBaseChangeRight,Category.assoc]
      · simp [relativeProductBaseChangeHom,relativeProductBaseChangeInv,
          relativeProductBaseChangeRight,Category.assoc,pullback.condition]

@[reassoc]
theorem relativeProductBaseChangeIso_hom_fst_fst :
    (relativeProductBaseChangeIso p f).hom ≫ pullback.fst _ _ ≫ pullback.fst p f =
      pullback.fst _ _ ≫ pullback.fst p p := by
  simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
    relativeProductBaseChangeLeft]

@[reassoc]
theorem relativeProductBaseChangeIso_hom_snd_fst :
    (relativeProductBaseChangeIso p f).hom ≫ pullback.snd _ _ ≫ pullback.fst p f =
      pullback.fst _ _ ≫ pullback.snd p p := by
  simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
    relativeProductBaseChangeRight]

@[reassoc]
theorem relativeProductBaseChangeIso_hom_fst_snd :
    (relativeProductBaseChangeIso p f).hom ≫ pullback.fst _ _ ≫ pullback.snd p f =
      pullback.snd _ _ := by
  simp [relativeProductBaseChangeIso,relativeProductBaseChangeHom,
    relativeProductBaseChangeLeft]

end VasiuICM
#print axioms VasiuICM.relativeProductBaseChangeIso
#print axioms VasiuICM.relativeProductBaseChangeIso_hom_fst_fst
#print axioms VasiuICM.relativeProductBaseChangeIso_hom_snd_fst

import Mathlib.AlgebraicGeometry.Pullbacks

/-! Literal scheme target lifts and their actual Cartesian squares.
No group objects or extra comparison isomorphisms occur. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.LiteralSchemeLift

section One
variable {X Y S T U : Scheme}
  (q : X ⟶ Y) (a : X ⟶ S) (p : Y ⟶ T)
  (b : S ⟶ U) (c : U ⟶ T) (h : q ≫ p = a ≫ (b ≫ c))

def targetLift : X ⟶ pullback p c :=
  pullback.lift q (a ≫ b) (by simpa only [Category.assoc] using! h)

@[reassoc] theorem targetLift_fst : targetLift q a p b c h ≫ pullback.fst p c = q :=
  pullback.lift_fst ..

@[reassoc] theorem targetLift_snd : targetLift q a p b c h ≫ pullback.snd p c = a ≫ b :=
  pullback.lift_snd ..

theorem targetLift_cartesian (H : IsPullback q a p (b ≫ c)) :
    IsPullback (targetLift q a p b c h) a (pullback.snd p c) b := by
  have outer : IsPullback (targetLift q a p b c h ≫ pullback.fst p c)
      a p (b ≫ c) := by
    rw [targetLift_fst]
    exact H
  exact IsPullback.of_right outer (targetLift_snd q a p b c h)
    (IsPullback.of_hasPullback p c)
end One

section Restriction
variable {X U S S₀ : Scheme} (p : X ⟶ U)
  (u : S ⟶ U) (u₀ : S₀ ⟶ U) (α : S ⟶ S₀) (ha : α ≫ u₀ = u)

def restriction : pullback p u ⟶ pullback p u₀ :=
  targetLift (pullback.fst p u) (pullback.snd p u) p α u₀
    (by rw [ha]; exact pullback.condition)

@[reassoc] theorem restriction_fst : restriction p u u₀ α ha ≫ pullback.fst p u₀ = pullback.fst p u :=
  targetLift_fst ..

@[reassoc] theorem restriction_snd : restriction p u u₀ α ha ≫ pullback.snd p u₀ = pullback.snd p u ≫ α :=
  targetLift_snd ..

theorem restriction_cartesian :
    IsPullback (restriction p u u₀ α ha) (pullback.snd p u) (pullback.snd p u₀) α := by
  unfold restriction
  apply targetLift_cartesian
  rw [ha]
  exact IsPullback.of_hasPullback p u
end Restriction

section Two
variable {X Y S T U V : Scheme}
  (q : X ⟶ Y) (a : X ⟶ S) (p : Y ⟶ T)
  (b : S ⟶ V) (c₂ : V ⟶ U) (c₁ : U ⟶ T)
  (h : q ≫ p = a ≫ ((b ≫ c₂) ≫ c₁))

def doubleLift : X ⟶ pullback (pullback.snd p c₁) c₂ :=
  targetLift (targetLift q a p (b ≫ c₂) c₁ h) a (pullback.snd p c₁) b c₂
    (targetLift_snd q a p (b ≫ c₂) c₁ h)

@[reassoc] theorem doubleLift_fst_fst :
    doubleLift q a p b c₂ c₁ h ≫ pullback.fst (pullback.snd p c₁) c₂ ≫ pullback.fst p c₁ = q := by
  dsimp only [doubleLift]
  rw [← Category.assoc, targetLift_fst, targetLift_fst]

@[reassoc] theorem doubleLift_snd :
    doubleLift q a p b c₂ c₁ h ≫ pullback.snd (pullback.snd p c₁) c₂ = a ≫ b :=
  targetLift_snd ..

theorem doubleLift_cartesian (H : IsPullback q a p ((b ≫ c₂) ≫ c₁)) :
    IsPullback (doubleLift q a p b c₂ c₁ h) a (pullback.snd (pullback.snd p c₁) c₂) b :=
  targetLift_cartesian _ _ _ _ _ _ (targetLift_cartesian q a p (b ≫ c₂) c₁ h H)
end Two

end VasiuICM.LiteralSchemeLift
#print axioms VasiuICM.LiteralSchemeLift.targetLift_cartesian
#print axioms VasiuICM.LiteralSchemeLift.restriction_cartesian
#print axioms VasiuICM.LiteralSchemeLift.doubleLift_cartesian
#print axioms VasiuICM.LiteralSchemeLift.doubleLift_fst_fst

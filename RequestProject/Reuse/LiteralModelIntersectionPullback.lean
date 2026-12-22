import RequestProject.Reuse.LiteralSchemeTargetLift

/-! Base change of an actual scalar intersection, on literal pullback carriers. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X S B C T : Scheme} (p : X ⟶ S)
  (a : T ⟶ B) (b : T ⟶ C) (c : B ⟶ S) (d : C ⟶ S)
  (H : IsPullback a b c d)

def literalModelIntersectionLeft : pullback p (a ≫ c) ⟶ pullback p c :=
  LiteralSchemeLift.restriction p (a ≫ c) c a rfl

def literalModelIntersectionRight : pullback p (a ≫ c) ⟶ pullback p d :=
  LiteralSchemeLift.restriction p (a ≫ c) d b H.w.symm

/-- The scalar cartesian square stays cartesian after base change to X. -/
theorem literalModelIntersection_isPullback :
    IsPullback (literalModelIntersectionLeft p a c)
      (literalModelIntersectionRight p a b c d H) (pullback.fst p c) (pullback.fst p d) := by
  have hw : literalModelIntersectionLeft p a c ≫ pullback.fst p c =
      literalModelIntersectionRight p a b c d H ≫ pullback.fst p d := by
    simp only [literalModelIntersectionLeft,literalModelIntersectionRight,
      LiteralSchemeLift.restriction_fst]
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ hw)
  apply PullbackCone.isLimitAux'
  intro v
  dsimp only [PullbackCone.mk_pt, PullbackCone.mk_fst, PullbackCone.mk_snd]
  have hc : (v.fst ≫ pullback.snd p c) ≫ c = (v.snd ≫ pullback.snd p d) ≫ d := by
    calc
      _ = (v.fst ≫ pullback.fst p c) ≫ p := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc]
      _ = (v.snd ≫ pullback.fst p d) ≫ p := congrArg (fun f => f ≫ p) v.condition
      _ = _ := by rw [Category.assoc, pullback.condition, ← Category.assoc]
  let t := H.lift (v.fst ≫ pullback.snd p c) (v.snd ≫ pullback.snd p d) hc
  have htA : t ≫ a = v.fst ≫ pullback.snd p c := H.lift_fst _ _ _
  have htB : t ≫ b = v.snd ≫ pullback.snd p d := H.lift_snd _ _ _
  let l : v.pt ⟶ pullback p (a ≫ c) := pullback.lift (v.fst ≫ pullback.fst p c) t (by
    rw [← Category.assoc, htA, Category.assoc, pullback.condition, Category.assoc])
  have hlF : l ≫ pullback.fst p (a ≫ c) = v.fst ≫ pullback.fst p c := pullback.lift_fst ..
  have hlS : l ≫ pullback.snd p (a ≫ c) = t := pullback.lift_snd ..
  refine ⟨l, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [Category.assoc,literalModelIntersectionLeft,LiteralSchemeLift.restriction_fst]
      exact hlF
    · simp only [Category.assoc,literalModelIntersectionLeft,LiteralSchemeLift.restriction_snd]
      rw [← Category.assoc,hlS,htA]
  · apply pullback.hom_ext
    · simp only [Category.assoc,literalModelIntersectionRight,LiteralSchemeLift.restriction_fst]
      exact hlF.trans v.condition
    · simp only [Category.assoc,literalModelIntersectionRight,LiteralSchemeLift.restriction_snd]
      rw [← Category.assoc,hlS,htB]
  · intro m hm₁ hm₂
    apply pullback.hom_ext
    · rw [hlF]
      have hm := congrArg (fun f => f ≫ pullback.fst p c) hm₁
      simpa only [Category.assoc,literalModelIntersectionLeft,LiteralSchemeLift.restriction_fst] using! hm
    · rw [hlS]
      apply H.hom_ext
      · rw [htA]
        have hm := congrArg (fun f => f ≫ pullback.snd p c) hm₁
        simpa only [Category.assoc,literalModelIntersectionLeft,LiteralSchemeLift.restriction_snd] using! hm
      · rw [htB]
        have hm := congrArg (fun f => f ≫ pullback.snd p d) hm₂
        simpa only [Category.assoc,literalModelIntersectionRight,LiteralSchemeLift.restriction_snd] using! hm
end VasiuICM
#print axioms VasiuICM.literalModelIntersection_isPullback

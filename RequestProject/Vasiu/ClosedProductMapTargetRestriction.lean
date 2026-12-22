import RequestProject.Vasiu.RelativeGraphClosureChart

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {X P S Z : Scheme.{u}} (p : X ⟶ S) (q : P ⟶ S)
  (γ : Z ⟶ pullback p q) (V : P.Opens)

def productTargetOpenMap : pullback p (V.ι ≫ q) ⟶ pullback p q :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ V.ι)
    (by simpa only [Category.assoc] using! pullback.condition (f := p) (g := V.ι ≫ q))

theorem productTargetOpenMap_isPullback :
    IsPullback (productTargetOpenMap p q V) (pullback.snd p (V.ι ≫ q))
      (pullback.snd p q) V.ι := by
  have H : IsPullback (productTargetOpenMap p q V ≫ pullback.fst p q)
      (pullback.snd p (V.ι ≫ q)) p (V.ι ≫ q) := by
    simpa only [productTargetOpenMap,pullback.lift_fst] using!
      (IsPullback.of_hasPullback p (V.ι ≫ q))
  exact H.of_right (pullback.lift_snd ..) (IsPullback.of_hasPullback p q)

def productMapTargetRestriction :
    ((γ ≫ pullback.snd p q) ⁻¹ᵁ V).toScheme ⟶ pullback p (V.ι ≫ q) :=
  pullback.lift (((γ ≫ pullback.snd p q) ⁻¹ᵁ V).ι ≫ γ ≫ pullback.fst p q)
    ((γ ≫ pullback.snd p q) ∣_ V) (by
      rw [Category.assoc,Category.assoc,pullback.condition]
      rw [morphismRestrict_ι_assoc]
      simp only [Category.assoc])

theorem productMapTargetRestriction_isPullback :
    IsPullback (productMapTargetRestriction p q γ V)
      ((γ ≫ pullback.snd p q) ⁻¹ᵁ V).ι (productTargetOpenMap p q V) γ := by
  have hc : productMapTargetRestriction p q γ V ≫ productTargetOpenMap p q V =
      ((γ ≫ pullback.snd p q) ⁻¹ᵁ V).ι ≫ γ := by
    apply pullback.hom_ext
    · simp [productMapTargetRestriction,productTargetOpenMap]
    · simp [productMapTargetRestriction,productTargetOpenMap,morphismRestrict_ι]
  have H : IsPullback
      (productMapTargetRestriction p q γ V ≫ pullback.snd p (V.ι ≫ q))
      ((γ ≫ pullback.snd p q) ⁻¹ᵁ V).ι V.ι (γ ≫ pullback.snd p q) := by
    simpa only [productMapTargetRestriction,pullback.lift_snd] using!
      isPullback_morphismRestrict (γ ≫ pullback.snd p q) V
  exact H.of_right hc (productTargetOpenMap_isPullback p q V).flip

instance productMapTargetRestriction_isClosedImmersion [IsClosedImmersion γ] :
    IsClosedImmersion (productMapTargetRestriction p q γ V) :=
  MorphismProperty.of_isPullback (productMapTargetRestriction_isPullback p q γ V).flip
    inferInstance

end VasiuICM
#print axioms VasiuICM.productMapTargetRestriction_isPullback
#print axioms VasiuICM.productMapTargetRestriction_isClosedImmersion

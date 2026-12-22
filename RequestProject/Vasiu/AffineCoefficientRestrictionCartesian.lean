import RequestProject.Vasiu.AffineCoefficientBaseChangeCartesian

/-! The restriction of the SAME map to an actual target open remains its
actual Cartesian restriction after coefficient base change. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p) (U : Y.Opens)

include hf in
theorem coefficientRestriction_over :
    (f ∣_ U) ≫ (U.ι ≫ q) = (f ⁻¹ᵁ U).ι ≫ p := by
  rw [← Category.assoc,morphismRestrict_ι,Category.assoc,hf]

variable (E : Type u) [CommRing E] [Algebra D E]

theorem affineCoefficientRestriction_isPullback :
    IsPullback
      (affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q)
        (f ∣_ U) (coefficientRestriction_over p q f hf U) E)
      (affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) p (f ⁻¹ᵁ U).ι rfl E)
      (affineCoefficientBaseChangeMap (U.ι ≫ q) q U.ι rfl E)
      (affineCoefficientBaseChangeMap p q f hf E) := by
  have htop :
      affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q)
        (f ∣_ U) (coefficientRestriction_over p q f hf U) E ≫
        affineCoefficientBaseChangeMap (U.ι ≫ q) q U.ι rfl E =
      affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) p (f ⁻¹ᵁ U).ι rfl E ≫
        affineCoefficientBaseChangeMap p q f hf E := by
    apply pullback.hom_ext
    · simp only [Category.assoc,affineCoefficientBaseChangeMap_fst,
        affineCoefficientBaseChangeMap_fst_assoc,morphismRestrict_ι,
        morphismRestrict_ι_assoc]
    · simp only [Category.assoc,affineCoefficientBaseChangeMap_snd]
  apply (IsPullback.paste_vert_iff
    (affineCoefficientBaseChangeMap_isPullback p q f hf E) htop).mp
  simpa only [affineCoefficientBaseChangeMap_fst] using!
    (affineCoefficientBaseChangeMap_isPullback ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q)
      (f ∣_ U) (coefficientRestriction_over p q f hf U) E).paste_vert
        (isPullback_morphismRestrict f U)

end VasiuICM
#print axioms VasiuICM.coefficientRestriction_over
#print axioms VasiuICM.affineCoefficientRestriction_isPullback

import RequestProject.Vasiu.OriginalAffineCoefficientQuotient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The ACTUAL coefficient-thickening transitions are the canonical quotient
factor maps on the original affine global section ring. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
  (p : X ⟶ Spec (.of R)) (I : Ideal R)

@[reassoc] theorem originalAffineCoefficientQuotientIso_hom_quotient :
    letI := p.sectionsAlgebra ⊤
    (originalAffineCoefficientQuotientIso p I).hom ≫
      Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (I.map (algebraMap R Γ(X,⊤))))) =
      pullback.fst p (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫
        X.isoSpec.hom := by
  letI := p.sectionsAlgebra ⊤
  apply (cancel_epi (originalAffineCoefficientQuotientIso p I).inv).mp
  rw [Iso.inv_hom_id_assoc,← Category.assoc,
    originalAffineCoefficientQuotientIso_inv_fst]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

/-- No unnamed transition is inserted: the map is `Ideal.Quotient.factor`
for the original extended powers of I. -/
theorem originalAffineIdealPowerFamilyIso_transition {m n : ℕ} (h : m ≤ n) :
    letI := p.sectionsAlgebra ⊤
    idealPowerFamilyInclusion I p h ≫ (originalAffineIdealPowerFamilyIso p I n).hom =
      (originalAffineIdealPowerFamilyIso p I m).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor
          (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) :
            (I ^ (n+1)).map (algebraMap R Γ(X,⊤)) ≤
              (I ^ (m+1)).map (algebraMap R Γ(X,⊤))))) := by
  letI := p.sectionsAlgebra ⊤
  let q := Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((I ^ (n+1)).map (algebraMap R Γ(X,⊤)))))
  letI : IsClosedImmersion q := IsClosedImmersion.spec_of_surjective _
    (Ideal.Quotient.mk_surjective)
  apply (cancel_mono q).mp
  dsimp only [q,originalAffineIdealPowerFamilyIso]
  rw [Category.assoc,originalAffineCoefficientQuotientIso_hom_quotient,
    ← Category.assoc]
  refine (congrArg (fun f => f ≫ X.isoSpec.hom)
    (idealPowerFamilyInclusion_fst I p h)).trans ?_
  rw [Category.assoc,← Spec.map_comp]
  have hh := Ideal.Quotient.factor_comp_mk
    (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.add_le_add_right h 1)) :
      (I ^ (n+1)).map (algebraMap R Γ(X,⊤)) ≤
        (I ^ (m+1)).map (algebraMap R Γ(X,⊤)))
  have hs := congrArg (fun f : Γ(X,⊤) →+*
      Γ(X,⊤) ⧸ (I ^ (m+1)).map (algebraMap R Γ(X,⊤)) =>
        Spec.map (CommRingCat.ofHom f)) hh
  rw [← CommRingCat.ofHom_comp]
  rw [show Spec.map _ = Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk ((I ^ (m+1)).map (algebraMap R Γ(X,⊤))))) from hs]
  exact (originalAffineCoefficientQuotientIso_hom_quotient p (I ^ (m+1))).symm

end VasiuICM
#print axioms VasiuICM.originalAffineIdealPowerFamilyIso_transition

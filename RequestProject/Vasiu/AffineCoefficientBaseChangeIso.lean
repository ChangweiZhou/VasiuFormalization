import RequestProject.Vasiu.AffineStructuralSectionMap

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {D : Type u} [CommRing D] {X : Scheme.{u}} [IsAffine X]
  (p : X ⟶ Spec (.of D)) (E : Type u) [CommRing E] [Algebra D E]

def affineCoefficientBaseChangeIso :
    letI := p.sectionsAlgebra ⊤
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E))) ≅
      Spec (.of (E ⊗[D] Γ(X,⊤))) := by
  letI := p.sectionsAlgebra ⊤
  let β := Spec.map (CommRingCat.ofHom (algebraMap D E))
  let s := Spec.map (CommRingCat.ofHom (algebraMap D Γ(X,⊤)))
  exact asIso (pullback.map p β s β X.isoSpec.hom (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using! (affineStructural_spec_map p).symm)
    (by simp)) ≪≫ pullbackSymmetry s β ≪≫ pullbackSpecIso D E Γ(X,⊤)

@[reassoc]
theorem affineCoefficientBaseChangeIso_hom_right :
    letI := p.sectionsAlgebra ⊤
    (affineCoefficientBaseChangeIso p E).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Γ(X,⊤) →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom) =
      pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap D E))) ≫ X.isoSpec.hom := by
  letI := p.sectionsAlgebra ⊤
  simp [affineCoefficientBaseChangeIso,Category.assoc]

@[reassoc]
theorem affineCoefficientBaseChangeIso_hom_left :
    letI := p.sectionsAlgebra ⊤
    (affineCoefficientBaseChangeIso p E).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : E →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom) =
      pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E))) := by
  letI := p.sectionsAlgebra ⊤
  have ht : (pullbackSpecIso D E Γ(X,⊤)).hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : E →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom) =
      pullback.fst _ _ := by
    exact pullbackSpecIso_hom_fst D E Γ(X,⊤)
  dsimp only [affineCoefficientBaseChangeIso]
  simp only [Iso.trans_hom,asIso_hom,Category.assoc]
  rw [ht]
  simp [pullback.map]

@[reassoc]
theorem affineCoefficientBaseChangeIso_inv_fst :
    letI := p.sectionsAlgebra ⊤
    (affineCoefficientBaseChangeIso p E).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : Γ(X,⊤) →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom) ≫
      X.isoSpec.inv := by
  letI := p.sectionsAlgebra ⊤
  apply (cancel_epi (affineCoefficientBaseChangeIso p E).hom).mp
  rw [Iso.hom_inv_id_assoc,← Category.assoc,affineCoefficientBaseChangeIso_hom_right]
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]

@[reassoc]
theorem affineCoefficientBaseChangeIso_inv_snd :
    letI := p.sectionsAlgebra ⊤
    (affineCoefficientBaseChangeIso p E).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeft : E →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom) := by
  letI := p.sectionsAlgebra ⊤
  apply (cancel_epi (affineCoefficientBaseChangeIso p E).hom).mp
  rw [Iso.hom_inv_id_assoc,affineCoefficientBaseChangeIso_hom_left]

end VasiuICM
#print axioms VasiuICM.affineCoefficientBaseChangeIso
#print axioms VasiuICM.affineCoefficientBaseChangeIso_hom_right
#print axioms VasiuICM.affineCoefficientBaseChangeIso_hom_left
#print axioms VasiuICM.affineCoefficientBaseChangeIso_inv_fst
#print axioms VasiuICM.affineCoefficientBaseChangeIso_inv_snd

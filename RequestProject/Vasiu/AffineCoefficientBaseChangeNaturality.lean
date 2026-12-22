import RequestProject.Vasiu.AffineCoefficientBaseChangeIso

/-! SAME actual geometric base-change map, identified with the literal
coefficient extension of its original global-section algebra map. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)
  (E : Type u) [CommRing E] [Algebra D E]

def affineCoefficientBaseChangeMap :
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap D E))) ⟶
      pullback q (Spec.map (CommRingCat.ofHom (algebraMap D E))) :=
  pullback.map p (Spec.map (CommRingCat.ofHom (algebraMap D E)))
    q (Spec.map (CommRingCat.ofHom (algebraMap D E))) f (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using! hf.symm) (by simp)

theorem affineCoefficientBaseChangeIso_naturality [IsAffine X] [IsAffine Y] :
    letI := p.sectionsAlgebra ⊤
    letI := q.sectionsAlgebra ⊤
    (affineCoefficientBaseChangeIso p E).hom ≫ Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.map (AlgHom.id E E) (affineStructuralSectionMap p q f hf)).toRingHom) =
      affineCoefficientBaseChangeMap p q f hf E ≫ (affineCoefficientBaseChangeIso q E).hom := by
  letI := p.sectionsAlgebra ⊤
  letI := q.sectionsAlgebra ⊤
  let θ := affineStructuralSectionMap p q f hf
  let θE := Algebra.TensorProduct.map (AlgHom.id E E) θ
  have hR : CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Γ(Y,⊤) →ₐ[D] E ⊗[D] Γ(Y,⊤)).toRingHom ≫
      CommRingCat.ofHom θE.toRingHom = f.appTop ≫ CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : Γ(X,⊤) →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    simp [θE,θ,affineStructuralSectionMap]
  have hL : CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : E →ₐ[D] E ⊗[D] Γ(Y,⊤)).toRingHom ≫
      CommRingCat.ofHom θE.toRingHom = CommRingCat.ofHom
      (Algebra.TensorProduct.includeLeft : E →ₐ[D] E ⊗[D] Γ(X,⊤)).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    simp [θE]
  change (affineCoefficientBaseChangeIso p E).hom ≫ Spec.map (CommRingCat.ofHom θE.toRingHom) = _
  apply (cancel_mono (affineCoefficientBaseChangeIso q E).inv).mp
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]
  apply pullback.hom_ext
  · simp only [Category.assoc,affineCoefficientBaseChangeIso_inv_fst]
    rw [← Spec.map_comp_assoc,hR,Spec.map_comp_assoc,
      affineCoefficientBaseChangeIso_hom_right_assoc,Scheme.isoSpec_hom_naturality_assoc]
    simp [affineCoefficientBaseChangeMap,pullback.map,Category.assoc]
  · simp only [Category.assoc,affineCoefficientBaseChangeIso_inv_snd]
    rw [← Spec.map_comp,hL,affineCoefficientBaseChangeIso_hom_left]
    simp [affineCoefficientBaseChangeMap,pullback.map]

end VasiuICM
#print axioms VasiuICM.affineCoefficientBaseChangeMap
#print axioms VasiuICM.affineCoefficientBaseChangeIso_naturality

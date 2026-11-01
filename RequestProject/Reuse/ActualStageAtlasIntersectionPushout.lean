import RequestProject.Reuse.ActualStageAtlasRingDiagram
import RequestProject.Reuse.FaithfulCoherentSquarePushout
import RequestProject.Vasiu.OriginalModelIntersectionPushout

/-! Produce triple pushouts from original affine intersections and the SAME
ring-diagram readbacks, not from a supplied stage pushout. -/
set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas.RingDiagram
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {R : Type u} [CommRing R] {A : AbelianSchemeCore (Spec (.of R))}
variable {ι : Type v} [Fintype ι] {U : ι → A.carrier.affineOpens}
  {D : Type u} [CommRing D] [Algebra D R]
  {B : ι → Type u} [∀ i, CommRing (B i)] [∀ i, Algebra D (B i)]
  (F : RingDiagram A U D B)

/-- The two retained tensor legs force naturality of the tensor comparison. -/
theorem stageOriginalTensorIso_naturality (i j : ι) (hji : (U j).1 ≤ (U i).1) :
    CommRingCat.ofHom (tensorRightCoefficientAlgHom D R
      (F.stageRestriction ⟨(i,j),hji⟩)).toRingHom ≫ (F.stageOriginalTensorIso j).hom =
      (F.stageOriginalTensorIso i).hom ≫ A.carrier.presheaf.map (homOfLE hji).op := by
  letI := A.hom.sectionsAlgebra (U i).1
  letI := A.hom.sectionsAlgebra (U j).1
  have hleft (k : ι) (b : B k) :
      (F.stageOriginalTensorIso k).hom (b ⊗ₜ[D] (1:R)) = F.stageOriginalCoefficientMap k b :=
    congrArg (fun q : CommRingCat.of (B k) ⟶ Γ(A.carrier,(U k).1) => q b)
      (F.stageOriginalTensorIso_left k)
  have hright (k : ι) (s : R) :
      (F.stageOriginalTensorIso k).hom ((1:B k) ⊗ₜ[D] s) =
        (by letI := A.hom.sectionsAlgebra (U k).1; exact algebraMap R Γ(A.carrier,(U k).1) s) :=
    congrArg (fun q : CommRingCat.of R ⟶ Γ(A.carrier,(U k).1) => q s)
      (F.stageOriginalTensorIso_right k)
  apply CommRingCat.hom_ext
  apply Algebra.TensorProduct.ringHom_ext
  · ext b
    change (F.stageOriginalTensorIso j).hom
      (F.stageRestriction ⟨(i,j),hji⟩ b ⊗ₜ[D] (1:R)) =
      (A.carrier.presheaf.map (homOfLE hji).op)
        ((F.stageOriginalTensorIso i).hom (b ⊗ₜ[D] (1:R)))
    rw [hleft,hleft]
    exact congrArg (fun q : CommRingCat.of (B i) ⟶ Γ(A.carrier,(U j).1) => q b)
      (F.stageOriginalCoefficientMap_naturality ⟨(i,j),hji⟩)
  · ext s
    change (F.stageOriginalTensorIso j).hom
      (F.stageRestriction ⟨(i,j),hji⟩ 1 ⊗ₜ[D] s) =
      (A.carrier.presheaf.map (homOfLE hji).op)
        ((F.stageOriginalTensorIso i).hom ((1:B i) ⊗ₜ[D] s))
    rw [map_one,hright,hright]
    exact (A.affineAtlasRestriction (U i).1 (U j).1 hji).commutes s |>.symm

/-- Original affine intersection geometry produces the scalar-extended square. -/
theorem stageIntersection_coefficient_isPushout (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    IsPushout
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D R (F.stageRestriction ⟨(i,j),hji⟩)).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D R (F.stageRestriction ⟨(i,k),hki⟩)).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D R (F.stageRestriction ⟨(j,l),hlj⟩)).toRingHom)
      (CommRingCat.ofHom (tensorRightCoefficientAlgHom D R (F.stageRestriction ⟨(k,l),hlk⟩)).toRingHom) := by
  have H := affineIntersection_restriction_isPushout_of_eq (U i) (U j) (U k)
    (U l).1 hji hki hlj hlk hl
  exact H.of_iso' (F.stageOriginalTensorIso i) (F.stageOriginalTensorIso j)
    (F.stageOriginalTensorIso k) (F.stageOriginalTensorIso l)
    (F.stageOriginalTensorIso_naturality i j hji).symm
    (F.stageOriginalTensorIso_naturality i k hki).symm
    (F.stageOriginalTensorIso_naturality j l hlj).symm
    (F.stageOriginalTensorIso_naturality k l hlk).symm

/-- Faithful scalar extension reflects the actual triple pushout at this stage. -/
theorem stageIntersection_isPushout [Module.FaithfullyFlat D R] (i j k l : ι)
    (hji : (U j).1 ≤ (U i).1) (hki : (U k).1 ≤ (U i).1)
    (hlj : (U l).1 ≤ (U j).1) (hlk : (U l).1 ≤ (U k).1)
    (hl : (U l).1 = (U j).1 ⊓ (U k).1) :
    IsPushout
      (CommRingCat.ofHom (F.stageRestriction ⟨(i,j),hji⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(i,k),hki⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(j,l),hlj⟩).toRingHom)
      (CommRingCat.ofHom (F.stageRestriction ⟨(k,l),hlk⟩).toRingHom) := by
  have hs : (F.stageRestriction ⟨(j,l),hlj⟩).comp (F.stageRestriction ⟨(i,j),hji⟩) =
      (F.stageRestriction ⟨(k,l),hlk⟩).comp (F.stageRestriction ⟨(i,k),hki⟩) := by
    rw [F.composition,F.composition]
  exact coherentSquare_isPushout_of_faithful_coefficient D R
    (F.stageRestriction ⟨(i,j),hji⟩) (F.stageRestriction ⟨(i,k),hki⟩)
    (F.stageRestriction ⟨(j,l),hlj⟩) (F.stageRestriction ⟨(k,l),hlk⟩) hs
    (F.stageIntersection_coefficient_isPushout i j k l hji hki hlj hlk hl)

end VasiuICM.ActualStageAtlas.RingDiagram
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageOriginalTensorIso_naturality
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageIntersection_coefficient_isPushout
#print axioms VasiuICM.ActualStageAtlas.RingDiagram.stageIntersection_isPushout

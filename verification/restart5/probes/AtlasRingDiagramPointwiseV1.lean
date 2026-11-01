import RequestProject.Reuse.ActualStageAtlasRingDiagram

/-! Small constructor for the existing RingDiagram, discharging categorical
extensionality once with abstract rings rather than expanded localized tensors. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas
universe u v
variable {K : Type u} [CommRing K]
variable (A : AbelianSchemeCore (Spec (.of K))) {ι : Type v}
variable (U : ι → A.carrier.affineOpens)
variable (D : Type u) [CommRing D] [Algebra D K]
variable (B : ι → Type u) [∀ z, CommRing (B z)] [∀ z, Algebra D (B z)]

 def ringDiagramOfPointwiseData
    (F : (a : {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1}) → B a.1.1 →ₐ[D] B a.1.2)
    (hid : ∀ z, F ⟨(z,z),le_rfl⟩ = AlgHom.id D (B z))
    (hcomp : ∀ x y z (hyx : (U y).1 ≤ (U x).1) (hzy : (U z).1 ≤ (U y).1),
      (F ⟨(y,z),hzy⟩).comp (F ⟨(x,y),hyx⟩) = F ⟨(x,z),hzy.trans hyx⟩)
    (coeff : ∀ z, B z →+* Γ(A.carrier,(U z).1))
    (hnat : ∀ (a : {ij : ι × ι // (U ij.2).1 ≤ (U ij.1).1}) (x : B a.1.1),
      coeff a.1.2 (F a x) =
        (A.carrier.presheaf.map (homOfLE a.2).op) (coeff a.1.1 x))
    (cmp : ∀ z, B z ⊗[D] K ≃+* Γ(A.carrier,(U z).1))
    (hleft : ∀ z (x : B z), cmp z (x ⊗ₜ (1 : K)) = coeff z x)
    (hright : ∀ z, letI := A.hom.sectionsAlgebra (U z).1
      ∀ r : K, cmp z ((1 : B z) ⊗ₜ r) = algebraMap K Γ(A.carrier,(U z).1) r) :
    RingDiagram A U D B where
  stageRestriction := F
  identity := hid
  composition := hcomp
  stageOriginalCoefficientMap := fun z => CommRingCat.ofHom (coeff z)
  stageOriginalCoefficientMap_naturality := by
    intro a
    apply CommRingCat.hom_ext
    exact RingHom.ext (hnat a)
  stageOriginalTensorIso := fun z => (cmp z).toCommRingCatIso
  stageOriginalTensorIso_left := by
    intro z
    apply CommRingCat.hom_ext
    exact RingHom.ext (hleft z)
  stageOriginalTensorIso_right := by
    intro z
    apply CommRingCat.hom_ext
    exact RingHom.ext (hright z)

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.ringDiagramOfPointwiseData

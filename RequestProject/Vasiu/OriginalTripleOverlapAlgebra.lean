import RequestProject.Vasiu.OriginalTripleOverlapCyclic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Structural-R upgrades of the ACTUAL triple tensor and cyclic comparisons.
Every scalar action is A.hom.sectionsAlgebra on the original carrier opens. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- The tensor presentation respects the original base coefficients. -/
theorem exists_affineAtlas_triple_tensorAlgEquiv
    (U V W : A.carrier.affineOpens) :
    let UV := U.1 ⊓ V.1
    let UW := U.1 ⊓ W.1
    letI := A.hom.sectionsAlgebra U.1
    letI := A.hom.sectionsAlgebra UV
    letI := A.hom.sectionsAlgebra UW
    letI := A.hom.sectionsAlgebra (UV ⊓ UW)
    letI := (A.carrier.presheaf.map (homOfLE (show UV ≤ U.1 from inf_le_left)).op).hom.toAlgebra
    letI := (A.carrier.presheaf.map (homOfLE (show UW ≤ U.1 from inf_le_left)).op).hom.toAlgebra
    letI := IsScalarTower.of_algHom (A.affineAtlasRestriction U.1 UV inf_le_left)
    letI := IsScalarTower.of_algHom (A.affineAtlasRestriction U.1 UW inf_le_left)
    ∃ E : (Γ(A.carrier,UV) ⊗[Γ(A.carrier,U.1)] Γ(A.carrier,UW)) ≃ₐ[R]
        Γ(A.carrier,UV ⊓ UW),
      (∀ a : Γ(A.carrier,UV), E (a ⊗ₜ (1 : Γ(A.carrier,UW))) =
        A.carrier.presheaf.map (homOfLE inf_le_left).op a) ∧
      (∀ b : Γ(A.carrier,UW), E ((1 : Γ(A.carrier,UV)) ⊗ₜ b) =
        A.carrier.presheaf.map (homOfLE inf_le_right).op b) := by
  let UV := U.1 ⊓ V.1
  let UW := U.1 ⊓ W.1
  letI := A.hom.sectionsAlgebra U.1
  letI := A.hom.sectionsAlgebra UV
  letI := A.hom.sectionsAlgebra UW
  letI := A.hom.sectionsAlgebra (UV ⊓ UW)
  letI := (A.carrier.presheaf.map (homOfLE (show UV ≤ U.1 from inf_le_left)).op).hom.toAlgebra
  letI := (A.carrier.presheaf.map (homOfLE (show UW ≤ U.1 from inf_le_left)).op).hom.toAlgebra
  letI := IsScalarTower.of_algHom (A.affineAtlasRestriction U.1 UV inf_le_left)
  letI := IsScalarTower.of_algHom (A.affineAtlasRestriction U.1 UW inf_le_left)
  obtain ⟨e,heL,heR⟩ := A.exists_affineAtlas_triple_tensorSections U V W
  let E : (Γ(A.carrier,UV) ⊗[Γ(A.carrier,U.1)] Γ(A.carrier,UW)) ≃ₐ[R]
      Γ(A.carrier,UV ⊓ UW) :=
    AlgEquiv.ofCommutes (e := e) (by
        intro r
        change e (algebraMap R (Γ(A.carrier,UV) ⊗[Γ(A.carrier,U.1)] Γ(A.carrier,UW)) r) = _
        rw [Algebra.TensorProduct.algebraMap_apply, heL]
        exact (A.affineAtlasRestriction UV (UV ⊓ UW) inf_le_left).commutes r)
  exact ⟨E,heL,heR⟩

/-- Equality transport retains the literal structural scalar action. -/
def affineAtlasOpenSectionsCongr {U V : A.carrier.Opens} (h : U = V) :
    letI := A.hom.sectionsAlgebra U
    letI := A.hom.sectionsAlgebra V
    Γ(A.carrier,U) ≃ₐ[R] Γ(A.carrier,V) := by
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  refine AlgEquiv.ofCommutes (e := openSectionsCongr h) ?_
  intro r
  subst V
  simp [openSectionsCongr]
  rfl

def affineAtlasTripleCyclicAlgEquiv (U V W : A.carrier.Opens) :
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen U V W)
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen V W U)
    Γ(A.carrier,A.affineAtlasTripleOpen U V W) ≃ₐ[R]
      Γ(A.carrier,A.affineAtlasTripleOpen V W U) :=
  A.affineAtlasOpenSectionsCongr (A.affineAtlasTripleOpen_cyclic U V W)

theorem affineAtlasTripleCyclicAlgEquiv_restriction (U V W : A.carrier.Opens)
    (s : Γ(A.carrier,U ⊓ V)) :
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen U V W)
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen V W U)
    A.affineAtlasTripleCyclicAlgEquiv U V W
      (A.carrier.presheaf.map (homOfLE (show A.affineAtlasTripleOpen U V W ≤ U ⊓ V
        from inf_le_left)).op s) =
      A.carrier.presheaf.map (homOfLE (show A.affineAtlasTripleOpen V W U ≤ U ⊓ V
        from le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left))).op s := by
  exact A.affineAtlasTripleCyclic_restriction U V W s

theorem affineAtlasTripleCyclicAlgEquiv_cocycle (U V W : A.carrier.Opens)
    (s : Γ(A.carrier,A.affineAtlasTripleOpen U V W)) :
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen U V W)
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen V W U)
    letI := A.hom.sectionsAlgebra (A.affineAtlasTripleOpen W U V)
    A.affineAtlasTripleCyclicAlgEquiv W U V
      (A.affineAtlasTripleCyclicAlgEquiv V W U (A.affineAtlasTripleCyclicAlgEquiv U V W s)) = s := by
  exact A.affineAtlasTripleCyclic_cocycle U V W s

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_affineAtlas_triple_tensorAlgEquiv
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleCyclicAlgEquiv_cocycle

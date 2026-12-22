import RequestProject.Vasiu.OriginalAffineTripleSpecPullback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Spec of the inverse actual structural-R cyclic comparison, with the
precise contravariant orientation and equations required by native gluing. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def affineAtlasSpecCongr {U V : A.carrier.Opens} (h : U = V) :
    Spec Γ(A.carrier,U) ≅ Spec Γ(A.carrier,V) := by
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  exact (Scheme.Spec.mapIso
    (A.affineAtlasOpenSectionsCongr h).toRingEquiv.toCommRingCatIso.op).symm

theorem affineAtlasSpecCongr_hom {U V : A.carrier.Opens} (h : U = V) :
    (A.affineAtlasSpecCongr h).hom = A.affineAtlasSpecRestriction V U h.le := by
  change Spec.map (CommRingCat.ofHom (openSectionsCongr h).symm.toRingHom) = _
  rw [affineAtlasSpecRestriction_eq]
  congr 1

def affineAtlasTripleSpecCyclic (U V W : A.carrier.Opens) :
    Spec Γ(A.carrier,A.affineAtlasTripleOpen U V W) ≅
      Spec Γ(A.carrier,A.affineAtlasTripleOpen V W U) :=
  A.affineAtlasSpecCongr (A.affineAtlasTripleOpen_cyclic U V W)

/-- The EXACT b-leg square of GlueTriplePullbackTransport, with the pair
transition also the inverse-Spec of actual R-algebra equality transport. -/
theorem affineAtlasTripleSpecCyclic_fac (U V W : A.carrier.Opens) :
    (A.affineAtlasTripleSpecCyclic U V W).hom ≫
      A.affineAtlasSpecRestriction (V ⊓ U) (A.affineAtlasTripleOpen V W U) inf_le_right =
      A.affineAtlasSpecRestriction (U ⊓ V) (A.affineAtlasTripleOpen U V W) inf_le_left ≫
        (A.affineAtlasSpecCongr (inf_comm U V)).hom := by
  simp only [affineAtlasTripleSpecCyclic,affineAtlasSpecCongr_hom,
    affineAtlasSpecRestriction_comp]

/-- The actual original cyclic Spec maps satisfy the literal triple cocycle. -/
theorem affineAtlasTripleSpecCyclic_cocycle (U V W : A.carrier.Opens) :
    (A.affineAtlasTripleSpecCyclic U V W).hom ≫
      (A.affineAtlasTripleSpecCyclic V W U).hom ≫
      (A.affineAtlasTripleSpecCyclic W U V).hom = 𝟙 _ := by
  simp only [affineAtlasTripleSpecCyclic,affineAtlasSpecCongr_hom,
    affineAtlasSpecRestriction_comp]
  simp [affineAtlasSpecRestriction_eq]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleSpecCyclic_fac
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleSpecCyclic_cocycle

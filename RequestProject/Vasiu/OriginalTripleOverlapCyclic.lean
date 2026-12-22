import RequestProject.Vasiu.OriginalTripleOverlapTensorSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The cyclic triple maps come from equality of the SAME original opens.
The cocycle is proved for these maps before any coefficient descent. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Section transport along an actual equality of opens. -/
def openSectionsCongr {X : Scheme.{u}} {U V : X.Opens} (h : U = V) :
    Γ(X,U) ≃+* Γ(X,V) :=
  (X.presheaf.mapIso (eqToIso h.symm).op).commRingCatIsoToRingEquiv

theorem openSectionsCongr_restrict {X : Scheme.{u}} {U V W : X.Opens}
    (h : U = V) (hU : U ≤ W) (hV : V ≤ W) (s : Γ(X,W)) :
    openSectionsCongr h (X.presheaf.map (homOfLE hU).op s) =
      X.presheaf.map (homOfLE hV).op s := by
  subst V
  simp [openSectionsCongr]
  rfl

theorem openSectionsCongr_trans {X : Scheme.{u}} {U V W : X.Opens}
    (h : U = V) (k : V = W) (s : Γ(X,U)) :
    openSectionsCongr k (openSectionsCongr h s) = openSectionsCongr (h.trans k) s := by
  subst V
  subst W
  simp [openSectionsCongr]
  rfl

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

def affineAtlasTripleOpen (U V W : A.carrier.Opens) : A.carrier.Opens :=
  (U ⊓ V) ⊓ (U ⊓ W)

theorem affineAtlasTripleOpen_cyclic (U V W : A.carrier.Opens) :
    A.affineAtlasTripleOpen U V W = A.affineAtlasTripleOpen V W U := by
  simp [affineAtlasTripleOpen, inf_assoc, inf_comm, inf_left_comm]

def affineAtlasTripleCyclic (U V W : A.carrier.Opens) :
    Γ(A.carrier,A.affineAtlasTripleOpen U V W) ≃+*
      Γ(A.carrier,A.affineAtlasTripleOpen V W U) :=
  openSectionsCongr (A.affineAtlasTripleOpen_cyclic U V W)

/-- The actual common pair restriction agrees after the cyclic transition.
This is the section-level factorization required by native gluing t_fac. -/
theorem affineAtlasTripleCyclic_restriction (U V W : A.carrier.Opens)
    (s : Γ(A.carrier,U ⊓ V)) :
    A.affineAtlasTripleCyclic U V W
      (A.carrier.presheaf.map (homOfLE (show A.affineAtlasTripleOpen U V W ≤ U ⊓ V
        from inf_le_left)).op s) =
      A.carrier.presheaf.map (homOfLE (show A.affineAtlasTripleOpen V W U ≤ U ⊓ V
        from le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_left))).op s := by
  exact openSectionsCongr_restrict _ _ _ s

/-- Literal threefold identity on original section rings, not an equation
asserted after descent. -/
theorem affineAtlasTripleCyclic_cocycle (U V W : A.carrier.Opens)
    (s : Γ(A.carrier,A.affineAtlasTripleOpen U V W)) :
    A.affineAtlasTripleCyclic W U V
      (A.affineAtlasTripleCyclic V W U (A.affineAtlasTripleCyclic U V W s)) = s := by
  dsimp only [affineAtlasTripleCyclic]
  rw [openSectionsCongr_trans, openSectionsCongr_trans]
  simp [openSectionsCongr]
  rfl

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleCyclic_restriction
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasTripleCyclic_cocycle

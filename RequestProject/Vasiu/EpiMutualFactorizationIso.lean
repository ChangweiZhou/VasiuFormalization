import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Iso

/-! Two actual epi quotient maps with produced mutual factors determine an
isomorphism. No inverse or comparison is supplied. -/
noncomputable section
universe u v
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X E J : C}

def epiMutualFactorizationIso (m : X ⟶ E) (q : X ⟶ J) [Epi m] [Epi q]
    (s : E ⟶ J) (r : J ⟶ E) (hs : m ≫ s = q) (hr : q ≫ r = m) : J ≅ E where
  hom := r
  inv := s
  hom_inv_id := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,hr,hs,Category.comp_id]
  inv_hom_id := by
    apply (cancel_epi m).mp
    rw [← Category.assoc,hs,hr,Category.comp_id]

end VasiuICM
#print axioms VasiuICM.epiMutualFactorizationIso

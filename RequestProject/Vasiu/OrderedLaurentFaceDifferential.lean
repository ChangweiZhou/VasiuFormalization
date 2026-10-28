import RequestProject.Vasiu.OrderedLaurentAlternatingRealization
import RequestProject.Vasiu.PartialLaurentTupleDifferentialCoefficients

/-! Ordered faces and the finite signed restriction differential, on the
same powerset-card indices as the checked alternating realization. -/
noncomputable section
universe u
open scoped BigOperators
namespace VasiuICM
variable {N m : ℕ}

def orderedLaurentFace (S : OrderedLaurentIndex N (m+1)) (j : Fin (m+1)) :
    OrderedLaurentIndex N m :=
  Set.powersetCard.ofFinEmbEquiv
    (j.succAboveOrderEmb.trans (Set.powersetCard.ofFinEmbEquiv.symm S))

theorem orderedLaurentTuple_face (S : OrderedLaurentIndex N (m+1)) (j : Fin (m+1)) :
    orderedLaurentTuple N m (orderedLaurentFace S j) =
      j.removeNth (orderedLaurentTuple N (m+1) S) := by
  unfold orderedLaurentTuple orderedLaurentFace
  rw [Equiv.symm_apply_apply]
  rfl

abbrev orderedLaurentCoordinateSet (S : OrderedLaurentIndex N m) : Finset (Fin N) :=
  tupleCoordinateSet (orderedLaurentTuple N m S)

theorem orderedLaurentCoordinateSet_face_subset (S : OrderedLaurentIndex N (m+1)) (j : Fin (m+1)) :
    orderedLaurentCoordinateSet (orderedLaurentFace S j) ⊆ orderedLaurentCoordinateSet S := by
  change tupleCoordinateSet (orderedLaurentTuple N m (orderedLaurentFace S j)) ⊆ _
  rw [orderedLaurentTuple_face]
  exact tupleCoordinateSet_removeNth_subset _ _

theorem orderedLaurentCoordinateSet_nonempty (S : OrderedLaurentIndex N (m+1)) :
    (orderedLaurentCoordinateSet S).Nonempty := by
  refine ⟨orderedLaurentTuple N (m+1) S 0,?_⟩
  exact (mem_tupleCoordinateSet _ _).mpr ⟨0,rfl⟩

variable (R : Type u) [CommRing R]
def orderedLaurentDifferential
    (s : ∀ S : OrderedLaurentIndex N m, PartialLaurentRing N (orderedLaurentCoordinateSet S) R)
    (S : OrderedLaurentIndex N (m+1)) : PartialLaurentRing N (orderedLaurentCoordinateSet S) R :=
  ∑ j : Fin (m+1), (-1 : ℤ)^j.val •
    partialLaurentCoordinateRestriction R (orderedLaurentCoordinateSet_face_subset S j)
      (s (orderedLaurentFace S j))

end VasiuICM
#print axioms VasiuICM.orderedLaurentTuple_face
#print axioms VasiuICM.orderedLaurentCoordinateSet_face_subset

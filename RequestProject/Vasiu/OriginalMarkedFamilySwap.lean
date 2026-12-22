import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass
import RequestProject.Vasiu.IntrinsicThreeBasisSwap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual swap of the two ordered markings on the unchanged original
abelian family. Its quotient action is geometric, not classifier transport. -/
noncomputable section
open CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
variable {T : Type} [CommRing T]

def swap (A : OriginalMarkedFamily T) : OriginalMarkedFamily T where
  family := A.family
  relativeDimension := A.relativeDimension
  first := A.second
  second := A.first
  basis := CommGroupSchemeOver.IsDrinfeldBasisOver.swap_three
    A.family.toCommGroupSchemeOver (𝟙 _) A.first A.second A.basis
  three_isUnit := A.three_isUnit

@[simp] theorem swap_swap (A : OriginalMarkedFamily T) : A.swap.swap = A := by
  cases A
  rfl

theorem isIsomorphic_swap {A B : OriginalMarkedFamily T}
    (h : IsIsomorphic A B) : IsIsomorphic A.swap B.swap := by
  obtain ⟨e,he,h0,hP,hQ⟩ := h
  exact ⟨e,he,h0,hQ,hP⟩

def isoclassSwap : Isoclass T → Isoclass T :=
  Quotient.map swap (fun _ _ h => isIsomorphic_swap h)

@[simp] theorem isoclassSwap_mk (A : OriginalMarkedFamily T) :
    isoclassSwap A.toIsoclass = A.swap.toIsoclass := rfl

@[simp] theorem isoclassSwap_involutive (q : Isoclass T) :
    isoclassSwap (isoclassSwap q) = q := by
  refine Quotient.inductionOn q ?_
  intro A
  change A.swap.swap.toIsoclass = A.toIsoclass
  rw [swap_swap]

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.swap
#print axioms VasiuICM.OriginalMarkedFamily.isoclassSwap_involutive

import RequestProject.Vasiu.OriginalMarkedCarrierComparison

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original marked elliptic families over a fixed coefficient ring.
The bundle and its isomorphism-class quotient live in Type 1: no premature
smallness, equation presentation, or classifier-based replacement is used. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
namespace VasiuICM

structure OriginalMarkedFamily (T : Type) [CommRing T] : Type 1 where
  family : AbelianSchemeCore (Spec (CommRingCat.of T))
  relativeDimension : SmoothOfRelativeDimension 1 family.hom
  first : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) family.hom
  second : SchemeHomOver (𝟙 (Spec (CommRingCat.of T))) family.hom
  basis : family.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) first second
  three_isUnit : IsUnit (3 : T)

attribute [instance] OriginalMarkedFamily.relativeDimension

namespace OriginalMarkedFamily
variable {T : Type} [CommRing T]

/-- Actual marked carrier isomorphism, not equality of classifiers. -/
def IsIsomorphic (A B : OriginalMarkedFamily T) : Prop :=
  ∃ e : A.family.carrier ≅ B.family.carrier,
    AbelianSchemeCore.OriginalMarkedCarrierComparison A.family B.family
      A.first A.second B.first B.second e

theorem isIsomorphic_refl (A : OriginalMarkedFamily T) : IsIsomorphic A A := by
  refine ⟨Iso.refl _, ?_, ?_, ?_, ?_⟩ <;> simp

theorem isIsomorphic_symm {A B : OriginalMarkedFamily T}
    (h : IsIsomorphic A B) : IsIsomorphic B A := by
  obtain ⟨e,he,h0,hP,hQ⟩ := h
  refine ⟨e.symm, ?_, ?_, ?_, ?_⟩
  · change e.inv ≫ A.family.hom = B.family.hom
    rw [← he,Iso.inv_hom_id_assoc]
  · change B.family.one ≫ e.inv = A.family.one
    rw [← h0,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · change B.first.val ≫ e.inv = A.first.val
    rw [← hP,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  · change B.second.val ≫ e.inv = A.second.val
    rw [← hQ,Category.assoc,Iso.hom_inv_id,Category.comp_id]

theorem isIsomorphic_trans {A B C : OriginalMarkedFamily T}
    (h : IsIsomorphic A B) (k : IsIsomorphic B C) : IsIsomorphic A C := by
  obtain ⟨e,he,h0,hP,hQ⟩ := h
  obtain ⟨d,hd,d0,dP,dQ⟩ := k
  refine ⟨e ≪≫ d, ?_, ?_, ?_, ?_⟩
  · simpa only [Iso.trans_hom,Category.assoc,hd] using! he
  · simpa only [Iso.trans_hom,← Category.assoc,h0] using! d0
  · simpa only [Iso.trans_hom,← Category.assoc,hP] using! dP
  · simpa only [Iso.trans_hom,← Category.assoc,hQ] using! dQ

def markedSetoid (T : Type) [CommRing T] : Setoid (OriginalMarkedFamily T) where
  r := IsIsomorphic
  iseqv := ⟨isIsomorphic_refl, isIsomorphic_symm, isIsomorphic_trans⟩

/-- Literal quotient of original carriers by actual marked isomorphism. -/
abbrev Isoclass (T : Type) [CommRing T] : Type 1 := Quotient (markedSetoid T)

def toIsoclass (A : OriginalMarkedFamily T) : Isoclass T := Quotient.mk _ A

theorem toIsoclass_eq_iff (A B : OriginalMarkedFamily T) :
    A.toIsoclass = B.toIsoclass ↔ IsIsomorphic A B := Quotient.eq

end OriginalMarkedFamily
end VasiuICM
#print axioms VasiuICM.OriginalMarkedFamily.isIsomorphic_refl
#print axioms VasiuICM.OriginalMarkedFamily.isIsomorphic_symm
#print axioms VasiuICM.OriginalMarkedFamily.isIsomorphic_trans
#print axioms VasiuICM.OriginalMarkedFamily.toIsoclass_eq_iff

import RequestProject.Reuse.ElementwiseNilpotentCorrection
import RequestProject.Reuse.AdditiveDifferentialCokernelEquiv
noncomputable section
namespace VasiuICM
universe uL
variable (L : Type uL) [AddCommGroup L] (H : AddSubgroup L)
  (U : L →+ L) (δ : H →+ L)
  (hU : Function.Bijective (additiveCorrection L U))
  (hδ : ∀ h : H, δ h = U h - (h : L))

theorem additiveCorrection_subtype_range : H.subtype.range = H := by
  ext x
  constructor
  · rintro ⟨h, rfl⟩
    exact h.property
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

def additiveCorrectionCokernelEquiv : (L ⧸ H) ≃+ (L ⧸ δ.range) := by
  let C : L ≃+ L := AddEquiv.ofBijective (additiveCorrection L U) hU
  let negH : H ≃+ H := {
    toFun := fun h => -h
    invFun := fun h => -h
    left_inv := neg_neg
    right_inv := neg_neg
    map_add' := neg_add }
  have hc : ∀ h : H, C (H.subtype h) = δ (negH h) := by
    intro h
    change (h : L) - U h = δ (-h)
    rw [map_neg, hδ]
    abel
  exact (QuotientAddGroup.quotientAddEquivOfEq
    (additiveCorrection_subtype_range L H).symm).trans
    (additiveDifferentialCokernelEquiv H L H L H.subtype δ C negH hc)

theorem additiveCorrectionCokernelEquiv_mk (x : L) :
    additiveCorrectionCokernelEquiv L H U δ hU hδ (QuotientAddGroup.mk' H x) =
      QuotientAddGroup.mk' δ.range (x - U x) := by
  rfl

end VasiuICM
set_option pp.universes true
#check @VasiuICM.additiveCorrection_subtype_range
#print axioms VasiuICM.additiveCorrection_subtype_range
#check @VasiuICM.additiveCorrectionCokernelEquiv
#print axioms VasiuICM.additiveCorrectionCokernelEquiv
#check @VasiuICM.additiveCorrectionCokernelEquiv_mk
#print axioms VasiuICM.additiveCorrectionCokernelEquiv_mk

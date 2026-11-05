import RequestProject.Reuse.AdditiveCorrectionCokernelEquiv
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uL
variable (L : Type uL) [AddCommGroup L] (H : AddSubgroup L)
  (U : L →+ L) (δ : H →+ L)
  (hU : Function.Bijective (additiveCorrection L U))
  (hδ : ∀ h : H, δ h = U h - (h : L))

theorem consume_additiveCorrection_subtype_range : H.subtype.range = H :=
  additiveCorrection_subtype_range L H

def consume_additiveCorrectionCokernelEquiv : (L ⧸ H) ≃+ (L ⧸ δ.range) :=
  additiveCorrectionCokernelEquiv L H U δ hU hδ

theorem consume_additiveCorrectionCokernelEquiv_mk (x : L) :
    additiveCorrectionCokernelEquiv L H U δ hU hδ (QuotientAddGroup.mk' H x) =
      QuotientAddGroup.mk' δ.range (x - U x) :=
  additiveCorrectionCokernelEquiv_mk L H U δ hU hδ x
end VasiuICM

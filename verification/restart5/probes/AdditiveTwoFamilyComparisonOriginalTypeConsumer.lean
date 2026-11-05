import RequestProject.Reuse.AdditiveTwoFamilyComparison
set_option pp.universes true
noncomputable section
namespace VasiuICM
universe uH uH2 uL uL2 uM uA uB
variable (H : Type uH) (H2 : Type uH2) (L : Type uL) (L2 : Type uL2) (M : Type uM)
  [AddCommGroup H] [AddCommGroup H2] [AddCommGroup L] [AddCommGroup L2] [AddCommGroup M]
  (α : Type uA) (β : Type uB) (g1 : α → H) (g2 : β → H)
  (hind : ∀ C : H → Prop, C 0 → (∀ x y, C x → C y → C (x+y)) →
    (∀ a, C (g1 a)) → (∀ b, C (g2 b)) → ∀ h, C h)
  (eH : H ≃+ H2) (eL : L ≃+ L2) (j : L2 →+ M)
  (d : H →+ L) (D : H2 →+ M)
include hind in
theorem consume_additiveTwoFamilyComparison
    (h1 : ∀ a, D (eH (g1 a)) = j (eL (d (g1 a))))
    (h2 : ∀ b, D (eH (g2 b)) = j (eL (d (g2 b)))) :
    D.comp eH.toAddMonoidHom = j.comp (eL.toAddMonoidHom.comp d) ∧
      ∀ y : H2, D y ∈ j.range := additiveTwoFamilyComparison H H2 L L2 M α β g1 g2 hind eH eL j d D h1 h2
end VasiuICM

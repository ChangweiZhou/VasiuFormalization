import Mathlib.Algebra.Group.Subgroup.Ker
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
/-- Two actual generator identities imply both the full additive comparison and range preservation. -/
theorem additiveTwoFamilyComparison
    (h1 : ∀ a, D (eH (g1 a)) = j (eL (d (g1 a))))
    (h2 : ∀ b, D (eH (g2 b)) = j (eL (d (g2 b)))) :
    D.comp eH.toAddMonoidHom = j.comp (eL.toAddMonoidHom.comp d) ∧
      ∀ y : H2, D y ∈ j.range := by
  have he : ∀ h : H, D (eH h) = j (eL (d h)) := by
    apply hind (fun h => D (eH h) = j (eL (d h)))
    · simp only [map_zero]
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · exact h1
    · exact h2
  refine ⟨AddMonoidHom.ext he, ?_⟩
  intro y
  obtain ⟨x,rfl⟩ := eH.surjective y
  exact ⟨eL (d x), (he x).symm⟩
end VasiuICM
set_option pp.universes true
#check @VasiuICM.additiveTwoFamilyComparison
#print axioms VasiuICM.additiveTwoFamilyComparison

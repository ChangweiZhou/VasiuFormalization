import RequestProject.Vasiu.FiniteLevelNormalizerQuotientAction

/-! Successive genuine categorical quotients compose.
No freeness or finite-index assumption is used. Existence of the second
quotient remains an explicit input, not supplied by this lemma. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteLevel
universe u v
variable {G : Type v} [Group G] {S X Q R : Scheme.{u}} {f : X ⟶ S}
  (ρ : HeckeAction G f) (N : Subgroup G) [N.Normal]
  {π : X ⟶ Q} (hπ : IsFiniteLevelQuotient ρ N π)
  {q : Q ⟶ R}
  (hq : IsFiniteLevelQuotient (normalQuotientResidualAction ρ N hπ)
    (⊤ : Subgroup (G ⧸ N)) q)

include hπ hq in
 theorem residualQuotient_composite_isQuotient :
    IsFiniteLevelQuotient ρ (⊤ : Subgroup G) (π ≫ q) where
  invariant := by
    intro g hg
    calc
      (ρ g).toHom ≫ (π ≫ q) = ((ρ g).toHom ≫ π) ≫ q :=
        (Category.assoc _ _ _).symm
      _ = (π ≫ (normalQuotientResidualAction ρ N hπ (QuotientGroup.mk g)).toHom) ≫ q :=
        congrArg (fun k => k ≫ q) (normalQuotientResidualAction_projection ρ N hπ g).symm
      _ = π ≫ q := by
        rw [Category.assoc, hq.invariant (QuotientGroup.mk g) (Subgroup.mem_top _)]
  universal := by
    intro Z a ha
    obtain ⟨b, hb, hbuniq⟩ := hπ.universal a (fun n hn => ha n (Subgroup.mem_top n))
    have hbinv : ∀ r ∈ (⊤ : Subgroup (G ⧸ N)),
        (normalQuotientResidualAction ρ N hπ r).toHom ≫ b = b := by
      intro r hr
      refine QuotientGroup.induction_on r (fun g => ?_)
      apply hπ.hom_ext
      calc
        π ≫ ((normalQuotientResidualAction ρ N hπ (QuotientGroup.mk g)).toHom ≫ b) =
            ((ρ g).toHom ≫ π) ≫ b := by
          rw [← Category.assoc, normalQuotientResidualAction_projection]
        _ = (ρ g).toHom ≫ a := by rw [Category.assoc, hb]
        _ = a := ha g (Subgroup.mem_top g)
        _ = π ≫ b := hb.symm
    obtain ⟨c, hc, hcuniq⟩ := hq.universal b hbinv
    refine ⟨c, ?_, ?_⟩
    · dsimp only
      rw [Category.assoc, hc, hb]
    · intro c' hc'
      apply hcuniq c'
      apply hπ.hom_ext
      calc
        π ≫ (q ≫ c') = a := by simpa only [Category.assoc] using! hc'
        _ = π ≫ b := hb.symm

/-- Bundled form retains both literal quotient projections. -/
 def residualQuotientComposite : FiniteLevelQuotient ρ (⊤ : Subgroup G) where
  Q := R
  proj := π ≫ q
  isQuotient := residualQuotient_composite_isQuotient ρ N hπ hq

end VasiuICM.FiniteLevel
#print axioms VasiuICM.FiniteLevel.residualQuotient_composite_isQuotient
#print axioms VasiuICM.FiniteLevel.residualQuotientComposite

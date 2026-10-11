import RequestProject.Vasiu.IdentityPowerGraphTransport
import RequestProject.Reuse.AnthropicGraphDivisor
import RequestProject.Crystalline.AbelianSchemeCore

/-! # Finite flat thickenings of the original identity

The established repeated-graph relative divisor is transported from the
identity base change to the original carrier. Its finite, flat, finite
presentation and rank properties therefore hold for the literal power of
the original identity ideal. This is a finite-thickening result, not a
global-section or Riemann–Roch theorem.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

/-- Pullback of an ideal along an isomorphism retains its actual subscheme. -/
def idealComapSubschemeIso {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsIso f] : (I.comap f).subscheme ≅ I.subscheme :=
  I.comapIso f ≪≫ asIso (pullback.snd f I.subschemeι)

@[reassoc]
theorem idealComapSubschemeIso_hom_ι {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsIso f] :
    (idealComapSubschemeIso I f).hom ≫ I.subschemeι =
      (I.comap f).subschemeι ≫ f := by
  simp only [idealComapSubschemeIso, Iso.trans_hom, asIso_hom, Category.assoc]
  rw [← pullback.condition, ← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst]

/-- Powers of the actual section ideal define finite flat thickenings of
rank n, by reuse of the repeated-graph relative-divisor producer. -/
theorem section_ideal_power_finiteFlat_rank
    {X S : Scheme.{u}} (p : X ⟶ S) [IsSeparated p]
    [SmoothOfRelativeDimension 1 p]
    (e : S ⟶ X) (he : e ≫ p = 𝟙 S) (n : ℕ) :
    IsFinite ((e.ker ^ n).subschemeι ≫ p) ∧
    Flat ((e.ker ^ n).subschemeι ≫ p) ∧
    LocallyOfFinitePresentation ((e.ker ^ n).subschemeι ≫ p) ∧
    ∀ s : S, ((e.ker ^ n).subschemeι ≫ p).finrank s = n := by
  obtain ⟨D, hD⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph
    (fun _ : Fin n => e) (fun _ => he)
  have hI : D.I.comap (identityBaseChangeInv p) = e.ker ^ n := by
    rw [hD]
    exact repeatedGraphIdeal_comap_identityBaseChangeInv p e he n
  rw [← hI]
  let τ := idealComapSubschemeIso D.I (identityBaseChangeInv p)
  have hτ : τ.hom ≫ (D.I.subschemeι ≫ pullback.snd p (𝟙 S)) =
      (D.I.comap (identityBaseChangeInv p)).subschemeι ≫ p := by
    rw [← Category.assoc, idealComapSubschemeIso_hom_ι, Category.assoc,
      identityBaseChangeInv_snd]
  letI : IsFinite (D.I.subschemeι ≫ pullback.snd p (𝟙 S)) := D.isFinite
  letI : Flat (D.I.subschemeι ≫ pullback.snd p (𝟙 S)) := D.flat
  letI : LocallyOfFinitePresentation (D.I.subschemeι ≫ pullback.snd p (𝟙 S)) :=
    D.locallyOfFinitePresentation
  rw [← hτ]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro s
  rw [Scheme.Hom.finrank_comp_left_of_isIso]
  exact D.finrank_eq s

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The original abelian identity's nth infinitesimal neighborhood is finite
locally free of rank n over its original base, including n = 0. -/
theorem identity_ideal_power_finiteFlat_rank (n : ℕ) :
    IsFinite ((A.one.ker ^ n).subschemeι ≫ A.hom) ∧
    Flat ((A.one.ker ^ n).subschemeι ≫ A.hom) ∧
    LocallyOfFinitePresentation ((A.one.ker ^ n).subschemeι ≫ A.hom) ∧
    ∀ s : S, ((A.one.ker ^ n).subschemeι ≫ A.hom).finrank s = n :=
  section_ideal_power_finiteFlat_rank A.hom A.one
    A.toCommGroupSchemeOver.one_hom n

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.section_ideal_power_finiteFlat_rank
#print axioms VasiuICM.AbelianSchemeCore.identity_ideal_power_finiteFlat_rank

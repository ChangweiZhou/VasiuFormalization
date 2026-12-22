import RequestProject.Reuse.AnthropicKaehlerAffineSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original differential sections on affine opens, with the original
structural K action and exact native restriction square. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable {K : Type u} [CommRing K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K))

def affineKaehlerSectionsEquiv (U : X.Opens) (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    KaehlerDifferential K Γ(X, U) ≃ₗ[Γ(X, U)] Γ(f.kaehler, U) := by
  letI := f.sectionsAlgebra U
  exact LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
    (f.kaehlerToSections_bijective_of_isAffineOpen hU)

theorem affineKaehlerSectionsEquiv_symm_res
    (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (s : Γ(f.kaehler, U)) :
    (affineKaehlerSectionsEquiv f V hV).symm
      (f.kaehler.presheaf.map (homOfLE h).op s) =
    AnthropicKaehlerAffineSections.pmap f h
      ((affineKaehlerSectionsEquiv f U hU).symm s) := by
  apply (affineKaehlerSectionsEquiv f V hV).injective
  rw [LinearEquiv.apply_symm_apply]
  have hn := AnthropicKaehlerAffineSections.res_toSh f h
    ((affineKaehlerSectionsEquiv f U hU).symm s)
  change _ = f.kaehlerToSections V _
  exact (congrArg (AnthropicKaehlerAffineSections.res f h)
    ((affineKaehlerSectionsEquiv f U hU).apply_symm_apply s)).symm.trans hn

end VasiuICM
#print axioms VasiuICM.affineKaehlerSectionsEquiv
#print axioms VasiuICM.affineKaehlerSectionsEquiv_symm_res

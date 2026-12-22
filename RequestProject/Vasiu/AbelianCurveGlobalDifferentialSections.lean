import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodRelativeFrame
import RequestProject.Vasiu.AbelianSchemeReducedNoetherianSectionMaps
import RequestProject.Vasiu.ModuleGlobalFrameIso
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Actual global differentials of an abelian curve over a field

The differential frame is produced on the original carrier, using the group
law and smoothness. Properness and geometric connectedness then show that every
global differential is a unique base scalar times this frame. This supplies
the geometric H0 side of curve duality, without assuming a duality theorem.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Module

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A nowhere-vanishing differential on the whole original abelian curve. -/
theorem exists_global_differential_frame :
    ∃ ω : Γ(A.hom.kaehler, ⊤), Scheme.Modules.IsFrameOn ω ⊤ := by
  let s : Spec (CommRingCat.of K) := Classical.choice inferInstance
  obtain ⟨V, hV, hs, ω, hω⟩ := A.exists_differentialFrame_over_affineBaseOpen s
  have htop : V = ⊤ := by
    apply top_unique
    intro x hx
    simpa only [Subsingleton.elim x s] using! hs
  subst V
  exact ⟨ω, hω⟩

/-- Base scalars multiply the produced original differential, with no change of carrier. -/
def globalDifferentialScalarMap (ω : Γ(A.hom.kaehler, ⊤)) :
    Γ(Spec (CommRingCat.of K), ⊤) →ₗ[Γ(Spec (CommRingCat.of K), ⊤)]
      Γ((Scheme.Modules.pushforward A.hom).obj A.hom.kaehler, ⊤) where
  toFun a := A.hom.appTop a • ω
  map_add' a b := by rw [map_add, add_smul]
  map_smul' a b := by
    change A.hom.appTop (a * b) • ω = A.hom.appTop a • (A.hom.appTop b • ω)
    rw [map_mul, mul_smul]

/-- Every original global differential has a unique ground-field coefficient. -/
def globalDifferentialSectionsEquiv (ω : Γ(A.hom.kaehler, ⊤))
    (hω : Scheme.Modules.IsFrameOn ω ⊤) :
    Γ(Spec (CommRingCat.of K), ⊤) ≃ₗ[Γ(Spec (CommRingCat.of K), ⊤)]
      Γ((Scheme.Modules.pushforward A.hom).obj A.hom.kaehler, ⊤) :=
  LinearEquiv.ofBijective (A.globalDifferentialScalarMap ω) (by
    have hf : Function.Bijective (fun a : Γ(A.carrier, ⊤) => a • ω) := by
      simpa using! hω.bijective (W := ⊤) le_rfl le_rfl
    exact hf.comp (A.app_bijective_of_reduced_locallyNoetherian_base ⊤))

/-- The original differential H0 has dimension one over the original base field. -/
theorem global_differential_finrank :
    finrank Γ(Spec (CommRingCat.of K), ⊤)
      Γ((Scheme.Modules.pushforward A.hom).obj A.hom.kaehler, ⊤) = 1 := by
  letI := (isField_of_isIntegral_of_subsingleton (Spec (CommRingCat.of K))).toField
  obtain ⟨ω, hω⟩ := A.exists_global_differential_frame
  rw [← (A.globalDifferentialSectionsEquiv ω hω).finrank_eq]
  exact Module.finrank_self _

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_global_differential_frame
#print axioms VasiuICM.AbelianSchemeCore.global_differential_finrank

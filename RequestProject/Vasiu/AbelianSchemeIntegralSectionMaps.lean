import RequestProject.Vasiu.AbelianSchemeIntegralGlobalSections
import RequestProject.Vasiu.AbelianSchemeBaseChange

/-! # Actual section maps over every open of an integral base

For a nonempty open of the integral base, the original abelian scheme's
actual base change has the established global-functions equivalence.
The canonical pullback-restriction isomorphism identifies that map with
the literal structure-sheaf component of the original structure morphism.
The empty-open case follows from the subsingleton section rings.

This is a degree-zero section statement over an integral base. It introduces
no higher-cohomology, general-base-change, or positive-divisor-rank assertion.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM

/-- Restriction only conjugates the literal section map by canonical
section-ring isomorphisms. -/
theorem morphismRestrict_appTop_isIso_iff
    {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    IsIso (f ∣_ U).appTop ↔ IsIso (f.app U) := by
  rw [morphismRestrict_appTop, isIso_comp_right_iff]
  change IsIso (f.app (U.ι ''ᵁ ⊤)) ↔ IsIso (f.app U)
  rw [Scheme.Opens.ι_image_top]

namespace AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [AlgebraicGeometry.IsIntegral S]

/-- The actual structural section map is bijective on each nonempty open
of the original integral base. -/
theorem app_bijective_of_integral_base_of_nonempty
    (U : S.Opens) (hU : (U : Set S).Nonempty) :
    Function.Bijective (A.hom.app U) := by
  letI : Nonempty U.toScheme := hU.to_subtype
  letI : AlgebraicGeometry.IsIntegral U.toScheme :=
    AlgebraicGeometry.isIntegral_of_isOpenImmersion U.ι
  have hpb : Function.Bijective (CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop :=
    (A.baseChange U.ι).integralBaseGlobalSectionsRingEquiv.bijective
  letI : IsIso (CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hpb
  have hres : IsIso (A.hom ∣_ U).appTop := by
    change IsIso ((CategoryTheory.Limits.pullback.snd A.hom U.ι).appTop ≫
      (pullbackRestrictIsoRestrict A.hom U).inv.appTop)
    infer_instance
  letI : IsIso (A.hom.app U) :=
    (morphismRestrict_appTop_isIso_iff A.hom U).mp hres
  exact ConcreteCategory.bijective_of_isIso (A.hom.app U)

/-- The original structural pullback is bijective on sections over every
base open, including the empty open. -/
theorem app_bijective_of_integral_base (U : S.Opens) :
    Function.Bijective (A.hom.app U) := by
  by_cases hU : U = ⊥
  · subst U
    letI : Subsingleton Γ(A.carrier, A.hom ⁻¹ᵁ (⊥ : S.Opens)) := by
      rw [Scheme.Hom.preimage_bot]
      infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · exact A.app_bijective_of_integral_base_of_nonempty U
      ((TopologicalSpace.Opens.ne_bot_iff_nonempty U).mp hU)

/-- The canonical equivalence between the actual section rings on an open
of the integral base and its full inverse image in the original carrier. -/
def integralBaseSectionsRingEquiv (U : S.Opens) :
    Γ(S, U) ≃+* Γ(A.carrier, A.hom ⁻¹ᵁ U) :=
  RingEquiv.ofBijective (A.hom.app U).hom (A.app_bijective_of_integral_base U)

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.morphismRestrict_appTop_isIso_iff
#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_integral_base_of_nonempty
#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_integral_base
#print axioms VasiuICM.AbelianSchemeCore.integralBaseSectionsRingEquiv

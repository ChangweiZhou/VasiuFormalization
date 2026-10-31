import RequestProject.Conditional.FiniteLevelIntegralModels
import RequestProject.Vasiu.GroundAutomorphismActionOfContravariantMaps
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! Descent of a genuine action through a genuine quotient
by a normal subgroup. Apply with G=U and the restriction of the ambient action
when the subgroup is normal only in U. No finite-index, freeness, or existence
of any further quotient is asserted. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.FiniteLevel
universe u v
variable {G : Type v} [Group G] {S X Q : Scheme.{u}} {f : X ⟶ S}
  (ρ : HeckeAction G f) (N : Subgroup G) [N.Normal]
  {π : X ⟶ Q} (hπ : IsFiniteLevelQuotient ρ N π)

include hπ in
 theorem normalQuotient_action_invariant (g : G) :
    ∀ n ∈ N, (ρ n).toHom ≫ ((ρ g).toHom ≫ π) = (ρ g).toHom ≫ π := by
  intro n hn
  have hc : g * n * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem n hn g
  calc
    (ρ n).toHom ≫ ((ρ g).toHom ≫ π) = (ρ (g*n)).toHom ≫ π := by
      rw [map_mul, AutOver.toHom_mul, Category.assoc]
    _ = (ρ ((g*n*g⁻¹)*g)).toHom ≫ π := by simp only [mul_assoc, inv_mul_cancel, mul_one]
    _ = (ρ g).toHom ≫ π := by
      rw [map_mul, AutOver.toHom_mul, Category.assoc, hπ.invariant _ hc]

 def normalQuotientActionMap (g : G) : Q ⟶ Q :=
  hπ.desc ((ρ g).toHom ≫ π) (normalQuotient_action_invariant ρ N hπ g)

@[reassoc] theorem normalQuotientActionMap_projection (g : G) :
    π ≫ normalQuotientActionMap ρ N hπ g = (ρ g).toHom ≫ π :=
  hπ.proj_desc _ _

 theorem normalQuotientActionMap_one : normalQuotientActionMap ρ N hπ 1 = 𝟙 Q := by
  apply hπ.hom_ext
  rw [normalQuotientActionMap_projection, map_one, AutOver.toHom_one,
    Category.id_comp, Category.comp_id]

 theorem normalQuotientActionMap_mul (g h : G) :
    normalQuotientActionMap ρ N hπ (g*h) =
      normalQuotientActionMap ρ N hπ h ≫ normalQuotientActionMap ρ N hπ g := by
  apply hπ.hom_ext
  calc
    π ≫ normalQuotientActionMap ρ N hπ (g*h) = (ρ (g*h)).toHom ≫ π :=
      normalQuotientActionMap_projection ρ N hπ (g*h)
    _ = (ρ h).toHom ≫ ((ρ g).toHom ≫ π) := by
      rw [map_mul, AutOver.toHom_mul, Category.assoc]
    _ = (ρ h).toHom ≫ (π ≫ normalQuotientActionMap ρ N hπ g) := by
      rw [normalQuotientActionMap_projection]
    _ = π ≫ (normalQuotientActionMap ρ N hπ h ≫ normalQuotientActionMap ρ N hπ g) := by
      calc
        _ = ((ρ h).toHom ≫ π) ≫ normalQuotientActionMap ρ N hπ g :=
          (Category.assoc _ _ _).symm
        _ = (π ≫ normalQuotientActionMap ρ N hπ h) ≫ normalQuotientActionMap ρ N hπ g :=
          congrArg (fun k => k ≫ normalQuotientActionMap ρ N hπ g)
            (normalQuotientActionMap_projection ρ N hπ h).symm
        _ = _ := Category.assoc _ _ _

 theorem normalQuotientActionMap_over (g : G) :
    normalQuotientActionMap ρ N hπ g ≫ hπ.structMor = hπ.structMor := by
  apply hπ.hom_ext
  calc
    π ≫ (normalQuotientActionMap ρ N hπ g ≫ hπ.structMor) =
        (ρ g).toHom ≫ f := by
      rw [← Category.assoc, normalQuotientActionMap_projection, Category.assoc,
        hπ.proj_structMor]
    _ = f := AutOver.toHom_over (ρ g)
    _ = π ≫ hπ.structMor := hπ.proj_structMor.symm

 def normalQuotientAction : HeckeAction G hπ.structMor :=
  VasiuICM.groundActionOfContravariantMaps hπ.structMor
    (normalQuotientActionMap ρ N hπ) (normalQuotientActionMap_one ρ N hπ)
    (normalQuotientActionMap_mul ρ N hπ) (normalQuotientActionMap_over ρ N hπ)

@[reassoc] theorem normalQuotientAction_projection (g : G) :
    π ≫ (normalQuotientAction ρ N hπ g).toHom = (ρ g).toHom ≫ π :=
  normalQuotientActionMap_projection ρ N hπ g

 theorem normalQuotientAction_kernel : N ≤ (normalQuotientAction ρ N hπ).ker := by
  intro n hn
  change normalQuotientAction ρ N hπ n = 1
  apply AutOver.toHom_injective
  apply hπ.hom_ext
  rw [normalQuotientAction_projection, hπ.invariant n hn,
    AutOver.toHom_one, Category.comp_id]

 def normalQuotientResidualAction : HeckeAction (G ⧸ N) hπ.structMor :=
  QuotientGroup.lift N (normalQuotientAction ρ N hπ)
    (normalQuotientAction_kernel ρ N hπ)

@[simp] theorem normalQuotientResidualAction_mk (g : G) :
    normalQuotientResidualAction ρ N hπ (QuotientGroup.mk g) =
      normalQuotientAction ρ N hπ g := rfl

@[reassoc] theorem normalQuotientResidualAction_projection (g : G) :
    π ≫ (normalQuotientResidualAction ρ N hπ (QuotientGroup.mk g)).toHom =
      (ρ g).toHom ≫ π := normalQuotientAction_projection ρ N hπ g

end VasiuICM.FiniteLevel
#print axioms VasiuICM.FiniteLevel.normalQuotientAction
#print axioms VasiuICM.FiniteLevel.normalQuotientResidualAction_projection

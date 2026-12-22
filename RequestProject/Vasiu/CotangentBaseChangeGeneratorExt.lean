import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! Extensionality on the actual base-changed differentials. No freeness or
projectivity of the cotangent module is required. -/
noncomputable section
open TensorProduct
namespace VasiuICM.EtaleDeformation
universe u
variable (R B S : Type u) [CommRing R] [CommRing B] [CommRing S]
variable [Algebra R B] [Algebra B S]
variable {M : Type u} [AddCommGroup M] [Module S M]

theorem cotangentBaseChange_ext (f g : S ⊗[B] Ω[B⁄R] →ₗ[S] M)
    (h : ∀ b : B, f (1 ⊗ₜ[B] KaehlerDifferential.D R B b) =
      g (1 ⊗ₜ[B] KaehlerDifferential.D R B b)) : f = g := by
  letI : Module B M := Module.compHom M (algebraMap B S)
  letI : IsScalarTower B S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  apply AlgebraTensorModule.ext
  intro q ω
  have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D R B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  have hall : ∀ q : S, f (q ⊗ₜ[B] ω) = g (q ⊗ₜ[B] ω) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hω
    · rintro _ ⟨b,rfl⟩ q
      have he := (f.map_smul q (1 ⊗ₜ[B] KaehlerDifferential.D R B b)).trans
        ((congrArg (fun y : M => q • y) (h b)).trans
          (g.map_smul q (1 ⊗ₜ[B] KaehlerDifferential.D R B b)).symm)
      simpa only [TensorProduct.smul_tmul',smul_eq_mul,mul_one] using! he
    · intro q; simp
    · intro x y hx hy ex ey q
      simp only [tmul_add,map_add,ex,ey]
    · intro b x hx ex q
      simpa only [TensorProduct.smul_tmul] using! ex (b • q)
  exact hall q

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.cotangentBaseChange_ext

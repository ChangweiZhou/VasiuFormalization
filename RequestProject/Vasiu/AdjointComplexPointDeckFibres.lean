import RequestProject.Vasiu.StandardModularAdjointGenericObject
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Commute

/-! Actual complex-valued point fibres of the deck-invariant inclusion.
This proves exactly the orbit relation, not surjectivity of restriction and
not a topological or analytic quotient assertion. -/
noncomputable section
namespace VasiuICM.StandardModularAdjointGenericObject
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution

-- Pin the literal native self-action before localization instance search,
-- exactly as in the checked invariant-ring producer; no transported scalars.
local instance nativePointAffineSelfModule : Module AffineRing AffineRing :=
  Semiring.toModule
local instance nativePointAffineSelfDistribMulAction : DistribMulAction AffineRing AffineRing :=
  nativePointAffineSelfModule.toDistribMulAction

/-- The literal restriction of a complex point to the invariant subalgebra. -/
def complexPointRestriction (h : CoordinateRing →ₐ[ℚ] ℂ) : adjointSubalgebra →ₐ[ℚ] ℂ :=
  h.comp adjointSubalgebra.val

theorem complexPoint_ext_of_restriction_of_c
    (h g : CoordinateRing →ₐ[ℚ] ℂ)
    (ha : complexPointRestriction h = complexPointRestriction g)
    (hc : h c = g c) : h = g := by
  have hval (a : adjointSubalgebra) : h (a : CoordinateRing) = g (a : CoordinateRing) :=
    congrArg (fun f : adjointSubalgebra →ₐ[ℚ] ℂ => f a) ha
  apply AlgHom.ext
  intro x
  have hx : x ∈ Submodule.span adjointSubalgebra ({1,c} : Set CoordinateRing) := by
    rw [span_one_c_eq_top]
    trivial
  obtain ⟨a,b,hab⟩ := Submodule.mem_span_pair.mp hx
  rw [← hab]
  change h ((a : CoordinateRing) * 1 + (b : CoordinateRing) * c) =
    g ((a : CoordinateRing) * 1 + (b : CoordinateRing) * c)
  rw [map_add,map_add,map_mul,map_mul,map_mul,map_mul,map_one,map_one,hval a,hval b,hc]

theorem c_sq_mem_adjointSubalgebra : c ^ 2 ∈ adjointSubalgebra := by
  rw [mem_adjointSubalgebra_iff,map_pow,sigmaRingHom_c,neg_sq]

theorem complexPointRestriction_deck (g : CoordinateRing →ₐ[ℚ] ℂ) :
    complexPointRestriction (g.comp sigmaAlg) = complexPointRestriction g := by
  apply AlgHom.ext
  intro a
  change g (sigmaRingHom (a : CoordinateRing)) = g (a : CoordinateRing)
  rw [(mem_adjointSubalgebra_iff _).mp a.property]

/-- Two actual complex-valued cover points have the same invariant restriction
exactly when they are equal or differ by the actual deck involution. -/
theorem complexPointRestriction_eq_iff_deck
    (h g : CoordinateRing →ₐ[ℚ] ℂ) :
    complexPointRestriction h = complexPointRestriction g ↔
      h = g ∨ h = g.comp sigmaAlg := by
  constructor
  · intro ha
    have hs : h c ^ 2 = g c ^ 2 := by
      have hh := congrArg
        (fun f : adjointSubalgebra →ₐ[ℚ] ℂ => f ⟨c ^ 2,c_sq_mem_adjointSubalgebra⟩) ha
      change h (c ^ 2) = g (c ^ 2) at hh
      simpa only [map_pow] using! hh
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hs with hc | hc
    · exact Or.inl (complexPoint_ext_of_restriction_of_c h g ha hc)
    · right
      apply complexPoint_ext_of_restriction_of_c h (g.comp sigmaAlg)
      · exact ha.trans (complexPointRestriction_deck g).symm
      · change h c = g (sigmaRingHom c)
        rw [sigmaRingHom_c,map_neg]
        exact hc
  · rintro (rfl | rfl)
    · rfl
    · exact complexPointRestriction_deck g

end VasiuICM.StandardModularAdjointGenericObject
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPoint_ext_of_restriction_of_c
#print axioms VasiuICM.StandardModularAdjointGenericObject.c_sq_mem_adjointSubalgebra
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPointRestriction_deck
#print axioms VasiuICM.StandardModularAdjointGenericObject.complexPointRestriction_eq_iff_deck

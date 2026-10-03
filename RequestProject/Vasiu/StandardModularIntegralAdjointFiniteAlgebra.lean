import RequestProject.Vasiu.StandardModularIntegralDeckAction

/-!
# The finite algebra of the integral deck quotient

These existing proofs are isolated from the broad rational-production index.
They give the inverse-coordinate identities, the span by 1 and C, finiteness
and integrality over the actual fixed algebra, and the ring-level quotient
universal property. The declaration bodies and names are preserved.

This is the finite algebra needed for the residual torsor construction of
Va3 §3.4.5. It assumes neither a finite-level extension property nor a
production-level generic identification.
-/

noncomputable section
namespace VasiuICM
namespace StandardModularIntegralAdjointQuotient
open StandardModularIntegralLevelThree
open StandardModularIntegralDeckInvolution
attribute [local instance] StandardModularIntegralDeckQuotient.affineSelfDistribMulAction

local instance affineSelfModule (R : Type) [CommRing R] :
    Module (AffineRing R) (AffineRing R) := Semiring.toModule

section Base

variable (R : Type) [CommRing R]

/-- The inverse of the coordinate `C`. -/
def cInv : CoordinateRing R := ↑((c_isUnit R).unit⁻¹)

theorem c_mul_cInv : c R * cInv R = 1 := (c_isUnit R).unit.mul_inv

theorem sigmaRingHom_cInv : sigmaRingHom R (cInv R) = -cInv R := by
  have h1 : sigmaRingHom R (c R) * sigmaRingHom R (cInv R) = 1 := by
    rw [← map_mul, c_mul_cInv, map_one]
  rw [sigmaRingHom_c] at h1
  have h2 : (-c R) * (-cInv R) = 1 := by
    rw [neg_mul_neg]
    exact c_mul_cInv R
  calc sigmaRingHom R (cInv R) = ((-cInv R) * (-c R)) * sigmaRingHom R (cInv R) := by
        rw [mul_comm (-cInv R) (-c R), h2, one_mul]
    _ = (-cInv R) * ((-c R) * sigmaRingHom R (cInv R)) := by ring
    _ = -cInv R := by rw [h1, mul_one]

section TwoUnit

variable (h2 : IsUnit (2 : R))

include h2

theorem two_isUnit : IsUnit (2 : CoordinateRing R) := by
  have hu : IsUnit (algebraMap R (CoordinateRing R) (2 : R)) :=
    h2.map (algebraMap R (CoordinateRing R))
  rwa [map_ofNat] at hu

/-- The coordinate `C` is not deck invariant, so the adjoint ring is a proper
subring, provided `2` and `C` are not both zero — which is guaranteed by `2`
being a unit. -/
theorem c_not_mem_adjointSubalgebra (hc : (c R) ≠ 0) : c R ∉ adjointSubalgebra R := by
  intro hmem
  rw [mem_adjointSubalgebra_iff, sigmaRingHom_c] at hmem
  have h2c : (2 : CoordinateRing R) * c R = 0 := by linear_combination -hmem
  exact hc ((two_isUnit R h2).mul_right_eq_zero.mp h2c)

theorem sigmaRingHom_two_inv :
    sigmaRingHom R ↑((two_isUnit R h2).unit⁻¹) = ↑((two_isUnit R h2).unit⁻¹) := by
  set v : CoordinateRing R := ↑((two_isUnit R h2).unit⁻¹) with hv
  have hmul : (2 : CoordinateRing R) * v = 1 := (two_isUnit R h2).unit.mul_inv
  have hsig : (2 : CoordinateRing R) * sigmaRingHom R v = 1 := by
    have := congrArg (sigmaRingHom R) hmul
    rwa [map_mul, map_ofNat, map_one] at this
  calc sigmaRingHom R v = (v * 2) * sigmaRingHom R v := by
        rw [mul_comm v 2, hmul, one_mul]
    _ = v * (2 * sigmaRingHom R v) := by ring
    _ = v := by rw [hsig, mul_one]

/-- Every element of the cover ring is an `R^σ`-combination of `1` and `C`:
the invariant / anti-invariant decomposition. -/
theorem span_one_c_eq_top :
    Submodule.span (adjointSubalgebra R) ({1, c R} : Set (CoordinateRing R)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  set v : CoordinateRing R := ↑((two_isUnit R h2).unit⁻¹) with hv
  have hvsig : sigmaRingHom R v = v := sigmaRingHom_two_inv R h2
  have hv2 : v * 2 = 1 := by
    rw [mul_comm]
    exact (two_isUnit R h2).unit.mul_inv
  set u : CoordinateRing R := v * (x + sigmaRingHom R x) with hu
  set w : CoordinateRing R := v * (x - sigmaRingHom R x) with hw
  have hinv : sigmaRingHom R u = u := by
    rw [hu, map_mul, hvsig, map_add, sigmaRingHom_sigmaRingHom]
    ring
  have hwanti : sigmaRingHom R w = -w := by
    rw [hw, map_mul, hvsig, map_sub, sigmaRingHom_sigmaRingHom]
    ring
  have humem : u ∈ adjointSubalgebra R := (mem_adjointSubalgebra_iff R u).mpr hinv
  have hamem : (w * c R * cInv R ^ 2) ∈ adjointSubalgebra R := by
    rw [mem_adjointSubalgebra_iff, map_mul, map_mul, hwanti, sigmaRingHom_c, pow_two,
      map_mul, sigmaRingHom_cInv]
    ring
  have hac : (w * c R * cInv R ^ 2) * c R = w := by
    calc (w * c R * cInv R ^ 2) * c R = w * (c R * cInv R) ^ 2 := by ring
      _ = w := by rw [c_mul_cInv, one_pow, mul_one]
  have hsum : u + w = x := by
    rw [hu, hw, ← mul_add]
    have hxx : (x + sigmaRingHom R x) + (x - sigmaRingHom R x) = 2 * x := by ring
    rw [hxx, ← mul_assoc, hv2, one_mul]
  refine Submodule.mem_span_pair.mpr
    ⟨⟨u, humem⟩, ⟨w * c R * cInv R ^ 2, hamem⟩, ?_⟩
  have hsmul1 : (⟨u, humem⟩ : adjointSubalgebra R) • (1 : CoordinateRing R) = u := by
    change u * (1 : CoordinateRing R) = u
    ring
  have hsmul2 : (⟨w * c R * cInv R ^ 2, hamem⟩ : adjointSubalgebra R) • c R = w := by
    change (w * c R * cInv R ^ 2) * c R = w
    exact hac
  rw [hsmul1, hsmul2, hsum]

/-- **The cover is a finite module over the adjoint ring over `R`**: the
quotient morphism is finite. -/
theorem moduleFinite : Module.Finite (adjointSubalgebra R) (CoordinateRing R) := by
  classical
  refine ⟨⟨{1, c R}, ?_⟩⟩
  have hset : ((({1, c R} : Finset (CoordinateRing R)) : Set (CoordinateRing R))) =
      ({1, c R} : Set (CoordinateRing R)) := by simp
  rw [hset]
  exact span_one_c_eq_top R h2

/-- Consequently the cover ring is integral over the adjoint ring: the quotient
morphism is integral. -/
theorem isIntegral : Algebra.IsIntegral (adjointSubalgebra R) (CoordinateRing R) :=
  haveI := moduleFinite R h2
  Algebra.IsIntegral.of_finite _ _

end TwoUnit

/-- **The quotient universal property of the integral deck invariants.** -/
theorem adjoint_universal_property_ring {T : Type} [CommRing T]
    (h : T →+* CoordinateRing R) (hinv : (sigmaRingHom R).comp h = h) :
    ∃! h' : T →+* adjointSubalgebra R,
      ((adjointSubalgebra R).val :
        adjointSubalgebra R →ₐ[R] CoordinateRing R).toRingHom.comp h' = h := by
  have hmem : ∀ t : T, h t ∈ adjointSubalgebra R := by
    intro t
    rw [mem_adjointSubalgebra_iff]
    exact congrArg (fun g : T →+* CoordinateRing R => g t) hinv
  refine ⟨h.codRestrict (adjointSubalgebra R).toSubring hmem, ?_, ?_⟩
  · ext t
    rfl
  · intro h'' hh''
    refine RingHom.ext fun t => Subtype.ext ?_
    exact congrArg (fun g : T →+* CoordinateRing R => g t) hh''

end Base

end StandardModularIntegralAdjointQuotient
end VasiuICM
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.span_one_c_eq_top
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.isIntegral
#print axioms VasiuICM.StandardModularIntegralAdjointQuotient.adjoint_universal_property_ring

import RequestProject.Vasiu.WeierstrassCubicTriplingCoordinateMap

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! # The actual target-zero augmentation and its two-generator kernel

The point [0:1:0] in the existing Y-chart has ideal (u,v). This identifies its
scheme structure over the original coefficient ring, independently of any
group structure or discriminant hypothesis.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling
open WeierstrassCubicYChart
universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private theorem yRingHom_ext {S : Type*} [CommRing S]
    {f g : YAffineRing (curve a1 a3) →+* S}
    (hc : f.comp (algebraMap A _) = g.comp (algebraMap A _))
    (hu : f (affineU (curve a1 a3)) = g (affineU (curve a1 a3)))
    (hv : f (affineV (curve a1 a3)) = g (affineV (curve a1 a3))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun hc a
    · exact hu
  · exact hv

def targetZeroIdeal : Ideal (YAffineRing (curve a1 a3)) :=
  Ideal.span {affineU (curve a1 a3), affineV (curve a1 a3)}

abbrev TargetZeroAlgebra := YAffineRing (curve a1 a3) ⧸ targetZeroIdeal a1 a3

def targetZeroQuotient : YAffineRing (curve a1 a3) →+* TargetZeroAlgebra a1 a3 :=
  Ideal.Quotient.mk (targetZeroIdeal a1 a3)

@[simp] theorem targetZeroQuotient_u :
    targetZeroQuotient a1 a3 (affineU (curve a1 a3)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))

@[simp] theorem targetZeroQuotient_v :
    targetZeroQuotient a1 a3 (affineV (curve a1 a3)) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private theorem targetZeroIdeal_le_ker :
    targetZeroIdeal a1 a3 ≤ RingHom.ker (yAugmentation (curve a1 a3)) := by
  rw [targetZeroIdeal, Ideal.span_le]
  intro x hx
  rcases hx with rfl | hx
  · exact yAugmentation_affineU (curve a1 a3)
  · rcases Set.mem_singleton_iff.mp hx with rfl
    exact yAugmentation_affineV (curve a1 a3)

def targetZeroAugmentation : TargetZeroAlgebra a1 a3 →+* A :=
  Ideal.Quotient.lift (targetZeroIdeal a1 a3) (yAugmentation (curve a1 a3))
    (fun _ hx => targetZeroIdeal_le_ker a1 a3 hx)

def targetZeroCoefficients : A →+* TargetZeroAlgebra a1 a3 :=
  (targetZeroQuotient a1 a3).comp ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)))

/-- On the actual quotient, every function is its constant value at zero. -/
theorem targetZeroCoefficients_comp_augmentation :
    (targetZeroCoefficients a1 a3).comp (yAugmentation (curve a1 a3)) =
      targetZeroQuotient a1 a3 := by
  apply yRingHom_ext a1 a3
  · apply RingHom.ext
    intro a
    change targetZeroCoefficients a1 a3
      (yAugmentation (curve a1 a3) ((algebraMap A (YAffineRing (curve a1 a3)) : A →+* YAffineRing (curve a1 a3)) a)) = _
    rw [yAugmentation_base]
    rfl
  · change targetZeroCoefficients a1 a3 (yAugmentation (curve a1 a3) (affineU _)) = _
    rw [yAugmentation_affineU, map_zero, targetZeroQuotient_u]
  · change targetZeroCoefficients a1 a3 (yAugmentation (curve a1 a3) (affineV _)) = _
    rw [yAugmentation_affineV, map_zero, targetZeroQuotient_v]

def targetZeroQuotientEquiv : TargetZeroAlgebra a1 a3 ≃+* A :=
  RingEquiv.ofRingHom (targetZeroAugmentation a1 a3) (targetZeroCoefficients a1 a3) (by
    apply RingHom.ext
    intro a
    exact yAugmentation_base (curve a1 a3) a) (by
    apply RingHom.ext
    intro r
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun (targetZeroCoefficients_comp_augmentation a1 a3) b)

/-- The actual zero section has precisely the two-coordinate ideal. -/
theorem targetZeroIdeal_eq_ker :
    targetZeroIdeal a1 a3 = RingHom.ker (yAugmentation (curve a1 a3)) := by
  apply le_antisymm (targetZeroIdeal_le_ker a1 a3)
  intro b hb
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have h := DFunLike.congr_fun (targetZeroCoefficients_comp_augmentation a1 a3) b
  change targetZeroCoefficients a1 a3 (yAugmentation (curve a1 a3) b) = targetZeroQuotient a1 a3 b at h
  rw [RingHom.mem_ker.mp hb, map_zero] at h
  exact h.symm

@[simp] theorem targetZeroQuotientEquiv_base (a : A) :
    targetZeroQuotientEquiv a1 a3 (targetZeroCoefficients a1 a3 a) = a :=
  yAugmentation_base (curve a1 a3) a

end VasiuICM.WeierstrassCubic.Tripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.targetZeroIdeal_eq_ker
#print axioms VasiuICM.WeierstrassCubic.Tripling.targetZeroQuotientEquiv
#print axioms VasiuICM.WeierstrassCubic.Tripling.targetZeroQuotientEquiv_base

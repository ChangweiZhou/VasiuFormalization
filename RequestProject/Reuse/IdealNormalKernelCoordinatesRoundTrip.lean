import RequestProject.Reuse.IdealNormalFeedbackReconstruction

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (I K : Ideal A) (hKI : K ≤ I)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "b" => Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t)
local notation "c" => Module.Basis.prod (Pi.basisFun A l2) (Pi.basisFun A t2)

/-- Extracting the kernel-valued basis coordinates and rebuilding the column map recovers d. -/
theorem idealNormalKernelMapCoordinates_roundTrip
    (d : P →ₗ[A] P2) (hd : ∀ j i, (c).repr (d (b j)) i ∈ K) :
    idealNormalKernelColumnMap A K l t l2 t2
      (idealNormalFeedbackColumns A K l t l2 t2
        (idealNormalKernelMapCoordinates A K l t l2 t2 d hd)) = d := by
  apply (b).ext
  intro j
  apply (c).repr.injective
  ext i
  have h := idealNormalKernelColumnMap_repr A K l t l2 t2
    (idealNormalKernelMapCoordinates A K l t l2 t2 d hd) j i
  exact h

/-- A supplied literal Q restriction is necessarily the one rebuilt from kernel columns. -/
theorem idealNormalKernelMapCoordinates_restriction_roundTrip
    (d : P →ₗ[A] P2) (hd : ∀ j i, (c).repr (d (b j)) i ∈ K)
    (dq : Q →ₗ[A] Q2) (hcoe : ∀ q : Q, (dq q : P2) = d (q:P)) :
    idealNormalKernelColumnRestriction A I K hKI l t l2 t2
      (idealNormalFeedbackColumns A K l t l2 t2
        (idealNormalKernelMapCoordinates A K l t l2 t2 d hd)) = dq := by
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  have hc := idealNormalKernelColumnRestriction_coe A I K hKI l t l2 t2
    (idealNormalFeedbackColumns A K l t l2 t2
      (idealNormalKernelMapCoordinates A K l t l2 t2 d hd)) q
  have hm := idealNormalKernelMapCoordinates_roundTrip A K l t l2 t2 d hd
  have hv := congrArg (fun f : P →ₗ[A] P2 => f (q:P)) hm
  exact hc.trans (hv.trans (hcoe q).symm)
end VasiuICM

import RequestProject.Reuse.IdealNormalKernelCoordinatesRoundTrip
import RequestProject.Reuse.IdealNormalFeedbackCorrection
import RequestProject.Reuse.BasisIdealMultipleCoordinates

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "b" => Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t)
local notation "c" => Module.Basis.prod (Pi.basisFun A l2) (Pi.basisFun A t2)
local notation "Z" => ((l ⊕ t) × (l2 ⊕ t2) → K)

/-- A genuine kernel-valued compatible normal morphism vanishes. Its coefficient fixed-point
identity is derived from representation compatibility, not supplied as a premise. -/
theorem idealNormalKernelMorphism_eq_zero
    (hσ : ∀ z : K, σ (z:A) = (p:A)*(T z:A))
    (hD : ∀ z : K, D ⟨(z:A),hKI z.property⟩ = (T z:A))
    (hT : ∀ z : K, ∃ r : ℕ, T^[r] z = 0)
    (U : P ≃ₗ[A] P) (U2 : P2 ≃ₗ[A] P2)
    (d : P →ₗ[A] P2) (dq : Q →ₗ[A] Q2)
    (hcoe : ∀ q : Q, (dq q : P2) = d (q:P))
    (hker : ∀ v : P, d v ∈ K • (⊤ : Submodule A P2))
    (hrep : d.comp (idealNormalRepresentation A σ l t U) =
      idealNormalTargetRepresentation A I σ l t P2
        ((idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp dq)
        ((idealNormalFrobenius A σ (p:A) l2 t2 U2).comp d)) :
    d = 0 ∧ dq = 0 := by
  have hd : ∀ j i, (c).repr (d (b j)) i ∈ K := fun j i =>
    (basis_mem_ideal_smul_top_iff A P2 (l2 ⊕ t2) c K _).mp (hker (b j)) i
  let x := idealNormalKernelMapCoordinates A K l t l2 t2 d hd
  let cols := idealNormalFeedbackColumns A K l t l2 t2 x
  have hm := idealNormalKernelMapCoordinates_roundTrip A K l t l2 t2 d hd
  have hq := idealNormalKernelMapCoordinates_restriction_roundTrip A I K hKI
    l t l2 t2 d hd dq hcoe
  have hphi : idealNormalKernelColumnRepresentation A p I K hKI σ D l t l2 t2 U2 cols =
      idealNormalTargetRepresentation A I σ l t P2
        ((idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp dq)
        ((idealNormalFrobenius A σ (p:A) l2 t2 U2).comp d) := by
    change idealNormalTargetRepresentation A I σ l t P2
      ((idealNormalSubmoduleDivided A I σ D l2 t2 U2).comp
        (idealNormalKernelColumnRestriction A I K hKI l t l2 t2 cols))
      ((idealNormalFrobenius A σ (p:A) l2 t2 U2).comp
        (idealNormalKernelColumnMap A K l t l2 t2 cols)) = _
    rw [hq,hm]
  have hl : d = idealNormalFeedbackLinearMap A p I K hKI σ D l t l2 t2 U U2 x := by
    apply semilinearLinearizationCorrection_unique A σ P P2 b
      (idealNormalRepresentation A σ l t U) (idealNormalRepresentation_span A σ l t U)
      (idealNormalKernelColumnRepresentation A p I K hKI σ D l t l2 t2 U2 cols) d
    intro v
    have hr := congrArg (fun f : P →ₛₗ[σ] P2 => f v) hrep
    have hpv := congrArg (fun f : P →ₛₗ[σ] P2 => f v) hphi
    exact hr.trans hpv.symm
  have hfixed : x = idealNormalFeedbackValue A p K σ T l t l2 t2 U U2 x := by
    funext ji
    apply Subtype.ext
    have hv := congrArg (fun f : P →ₗ[A] P2 => (c).repr (f (b ji.1)) ji.2) hl
    have hf := idealNormalFeedbackValue_coe A p I K hKI σ D T l t l2 t2
      hσ hD U U2 x ji.1 ji.2
    exact hv.trans hf.symm
  have hx : x - idealNormalFeedbackValue A p K σ T l t l2 t2 U U2 x = 0 :=
    sub_eq_zero.mpr hfixed
  have hzero : (0:Z) - idealNormalFeedbackValue A p K σ T l t l2 t2 U U2 0 = 0 := by
    change (0:Z) - idealNormalFeedbackAddHom A p K σ T l t l2 t2 U U2 0 = 0
    rw [map_zero,sub_self]
  obtain ⟨y,hy,hunique⟩ := idealNormalFeedbackCorrection_existsUnique A p K σ T
    l t l2 t2 hT U U2 (0:Z)
  have hx0 : x = 0 := (hunique x hx).trans (hunique 0 hzero).symm
  have hd0 : d = 0 := by
    apply (b).ext
    intro j
    apply (c).repr.injective
    ext i
    have he := congrArg (fun z : K => (z:A)) (congrFun hx0 (j,i))
    change (c).repr (d (b j)) i = 0 at he
    simpa only [LinearMap.zero_apply,map_zero,Finsupp.zero_apply] using! he
  refine ⟨hd0,?_⟩
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  change (dq q : P2) = 0
  rw [hcoe,hd0]
  rfl
end VasiuICM

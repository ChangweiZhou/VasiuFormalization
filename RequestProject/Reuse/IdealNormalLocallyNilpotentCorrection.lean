import RequestProject.Reuse.IdealNormalFeedbackCorrection
import RequestProject.Reuse.IdealNormalFeedbackReconstruction
import RequestProject.Reuse.SemilinearCorrectionKernelCoordinates
import RequestProject.Reuse.NormalFeedbackReconstructionCompatibility

noncomputable section
namespace VasiuICM
variable (A : Type*) [CommRing A] (p : ℕ) (I K : Ideal A) (hKI : K ≤ I)
  (σ : A →+* A) (D : I →ₛₗ[σ] A) (T : K →ₛₗ[σ] K)
  (l t l' t' : Type*) [Fintype l] [Fintype t] [Fintype l'] [Fintype t']
local notation "P" => ((l → A) × (t → A))
local notation "P'" => ((l' → A) × (t' → A))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q'" => LinearMap.range (idealNormalInclusion A I l' t')
local notation "b" => Module.Basis.prod (Pi.basisFun A l) (Pi.basisFun A t)
local notation "b'" => Module.Basis.prod (Pi.basisFun A l') (Pi.basisFun A t')

/-- Conditional correction from a genuine initial Q map and defect-range certificate.
No target operator is assumed zero. Actual reduction produces these inputs separately. -/
theorem idealNormalLocallyNilpotent_exists_correction
    (hσ : ∀ z : K, σ (z:A) = (p:A)*(T z:A))
    (hD : ∀ z : K, D ⟨(z:A),hKI z.property⟩ = (T z:A))
    (hT : ∀ z : K, ∃ r : ℕ, T^[r] z = 0)
    (U : P ≃ₗ[A] P) (U' : P' ≃ₗ[A] P')
    (f0 : P →ₗ[A] P') (fq0 : Q →ₗ[A] Q')
    (hf0 : ∀ q : Q, (fq0 q : P') = f0 (q:P))
    (hη : ∀ v : P,
      (idealNormalTargetRepresentation A I σ l t P'
        ((idealNormalSubmoduleDivided A I σ D l' t' U').comp fq0)
        ((idealNormalFrobenius A σ (p:A) l' t' U').comp f0) -
        f0.comp (idealNormalRepresentation A σ l t U)) v ∈ K • (⊤ : Submodule A P')) :
    ∃ (δ : P →ₗ[A] P') (δq : Q →ₗ[A] Q'),
      (∀ q : Q, (δq q : P') = δ (q:P)) ∧
      (∀ v : P, δ v ∈ K • (⊤ : Submodule A P')) ∧
      (∀ q : Q, ((fq0+δq) q : P') = (f0+δ) (q:P)) ∧
      (f0+δ).comp (idealNormalRepresentation A σ l t U) =
        idealNormalTargetRepresentation A I σ l t P'
          ((idealNormalSubmoduleDivided A I σ D l' t' U').comp (fq0+δq))
          ((idealNormalFrobenius A σ (p:A) l' t' U').comp (f0+δ)) := by
  let Ψ := idealNormalRepresentation A σ l t U
  let η := idealNormalTargetRepresentation A I σ l t P'
    ((idealNormalSubmoduleDivided A I σ D l' t' U').comp fq0)
    ((idealNormalFrobenius A σ (p:A) l' t' U').comp f0) - f0.comp Ψ
  let d := semilinearLinearizationCorrection A σ P P' b Ψ
    (idealNormalRepresentation_span A σ l t U) η
  have hd : ∀ j i, (b').repr (d (b j)) i ∈ K := fun j i =>
    semilinearCorrection_basis_mem A σ P P' b b' Ψ
      (idealNormalRepresentation_span A σ l t U) η K hη j i
  let w := idealNormalKernelMapCoordinates A K l t l' t' d hd
  have hs := idealNormalFeedbackCorrection_existsUnique A p K σ T l t l' t' hT U U' w
  obtain ⟨x,hx,huniq⟩ := hs
  let cols := idealNormalFeedbackColumns A K l t l' t' x
  let δ := idealNormalKernelColumnMap A K l t l' t' cols
  let δq := idealNormalKernelColumnRestriction A I K hKI l t l' t' cols
  have hcoe : ∀ q : Q, (δq q : P') = δ (q:P) := fun q =>
    idealNormalKernelColumnRestriction_coe A I K hKI l t l' t' cols q
  have hrec := idealNormalFeedback_reconstruction A p I K hKI σ D T l t l' t' hσ hD U U' d hd x hx
  have hcomp := semilinearCorrection_reconstruction_comp A σ P P' b Ψ
    (idealNormalRepresentation_span A σ l t U)
    (idealNormalKernelColumnRepresentation A p I K hKI σ D l t l' t' U' cols) η δ hrec
  have hadd := idealNormalFeedback_add_representation A σ P' I l t Ψ Q'
    (idealNormalSubmoduleDivided A I σ D l' t' U')
    (idealNormalFrobenius A σ (p:A) l' t' U') f0 δ fq0 δq hf0 hcoe hcomp
  refine ⟨δ,δq,hcoe,?_,hadd.1,hadd.2⟩
  intro v
  apply (basis_mem_ideal_smul_top_iff A P' (l' ⊕ t') b' K _).mpr
  intro i
  change (b').repr (idealNormalKernelVector A K l' t'
    (idealNormalKernelColumns A K l t l' t' cols v)) i ∈ K
  cases i with
  | inl i =>
    simpa [idealNormalKernelVector, Pi.basisFun_repr] using!
      ((idealNormalKernelColumns A K l t l' t' cols v).1 i).property
  | inr i =>
    simpa [idealNormalKernelVector, Pi.basisFun_repr] using!
      ((idealNormalKernelColumns A K l t l' t' cols v).2 i).property

end VasiuICM

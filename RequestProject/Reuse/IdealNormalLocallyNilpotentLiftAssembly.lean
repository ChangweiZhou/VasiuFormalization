import RequestProject.Reuse.IdealNormalLocallyNilpotentCorrection
import RequestProject.Reuse.IdealNormalMorphismDefectRange
import RequestProject.Reuse.IdealNormalGivenRepresentationReadback
import RequestProject.Reuse.IdealNormalReductionLift

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (p : ℕ) (I : Ideal A) (J : Ideal B) (hKI : RingHom.ker r ≤ I)
  (σ : A →+* A) (τ : B →+* B) (D0 : I →ₛₗ[σ] A)
  (T : RingHom.ker r →ₛₗ[σ] RingHom.ker r)
  (l t l2 t2 : Type*) [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "PB" => ((l → B) × (t → B))
local notation "P2B" => ((l2 → B) × (t2 → B))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)
local notation "Q2B" => LinearMap.range (idealNormalInclusion B J l2 t2)
variable (U : ((l → A) × (t → A)) ≃ₗ[A] ((l → A) × (t → A)))
  (U2 : ((l2 → A) × (t2 → A)) ≃ₗ[A] ((l2 → A) × (t2 → A)))
local notation "Ds" => idealNormalSubmoduleDivided A I σ D0 l t U
local notation "Fs" => idealNormalFrobenius A σ (p:A) l t U
local notation "D2" => idealNormalSubmoduleDivided A I σ D0 l2 t2 U2
local notation "F2" => idealNormalFrobenius A σ (p:A) l2 t2 U2

/-- Produce the initial lift and defect range from genuine reduction diagrams, then correct it.
This conclusion is representation compatibility, not yet a packaged window equivalence. -/
theorem idealNormalLocallyNilpotent_exists_representation_lift
    (hrsurj : Function.Surjective r) (hIJ : Ideal.comap r J = I)
    (hσK : ∀ z : RingHom.ker r, σ (z:A) = (p:A)*(T z:A))
    (hDK : ∀ z : RingHom.ker r, D0 ⟨(z:A),hKI z.property⟩ = (T z:A))
    (hT : ∀ z : RingHom.ker r, ∃ s : ℕ, T^[s] z = 0)
    (DB : QB →ₛₗ[τ] PB) (FB : PB →ₛₗ[τ] PB)
    (D2B : Q2B →ₛₗ[τ] P2B) (F2B : P2B →ₛₗ[τ] P2B)
    (hD : ∀ q : Q, finiteCoordinateReduction A B r l t (Ds q) =
      DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (hF : ∀ v : P, finiteCoordinateReduction A B r l t (Fs v) =
      FB (finiteCoordinateReduction A B r l t v))
    (hD2 : ∀ q : Q2, finiteCoordinateReduction A B r l2 t2 (D2 q) =
      D2B (idealNormalSubmoduleReduction A B r I J l2 t2 hIJ q))
    (hF2 : ∀ v : P2, finiteCoordinateReduction A B r l2 t2 (F2 v) =
      F2B (finiteCoordinateReduction A B r l2 t2 v))
    (g : PB →ₗ[B] P2B) (gq : QB →ₗ[B] Q2B)
    (hg : ∀ q : QB, (gq q : P2B) = g (q:PB))
    (hgD : ∀ q : QB, g (DB q) = D2B (gq q))
    (hgF : ∀ v : PB, g (FB v) = F2B (g v)) :
    ∃ (f : P →ₗ[A] P2) (fq : Q →ₗ[A] Q2),
      (∀ q : Q, (fq q : P2) = f (q:P)) ∧
      f.comp (idealNormalRepresentation A σ l t U) =
        idealNormalTargetRepresentation A I σ l t P2 ((D2).comp fq) ((F2).comp f) ∧
      ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) =
        g (finiteCoordinateReduction A B r l t v) := by
  have hgQ : ∀ v ∈ QB, g v ∈ Q2B := by
    intro v hv
    rw [← hg ⟨v,hv⟩]
    exact (gq ⟨v,hv⟩).property
  obtain ⟨f0,hr0,hQ0⟩ := idealNormalReduction_exists_lift A B r hrsurj I J l t l2 t2 hIJ g hgQ
  let fq0 : Q →ₗ[A] Q2 := (f0.comp (LinearMap.range (idealNormalInclusion A I l t)).subtype).codRestrict Q2 (fun q => hQ0 q q.property)
  have hfq0 : ∀ q : Q, (fq0 q : P2) = f0 (q:P) := fun q => rfl
  have hr0' : ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f0 v) =
      g (finiteCoordinateReduction A B r l t v) := fun v => congrArg (fun m => m v) hr0
  have hη : ∀ v : P,
      (idealNormalTargetRepresentation A I σ l t P2 ((D2).comp fq0) ((F2).comp f0) -
        f0.comp (idealNormalRepresentation A σ l t U)) v ∈
          RingHom.ker r • (⊤ : Submodule A P2) := by
    intro v
    have hz := idealNormalMorphismDefect_mem_kernel_product A B r I J l t l2 t2 hIJ σ τ
      Ds Fs D2 F2 DB FB D2B F2B hD hF hD2 hF2 f0 g fq0 gq hfq0 hg hr0' hgD hgF v
    rw [idealNormalGivenRepresentation_normal A I σ D0 (p:A) l t U] at hz
    exact hz
  have hc := idealNormalLocallyNilpotent_exists_correction A p I (RingHom.ker r) hKI σ D0 T
    l t l2 t2 hσK hDK hT U U2 f0 fq0 hfq0 hη
  obtain ⟨δ,δq,hcoe,hδ,hsum,hrep⟩ := hc
  refine ⟨f0+δ,fq0+δq,hsum,hrep,?_⟩
  intro v
  have hz := (finiteCoordinateReduction_mem_kernel_product A B r l2 t2 (δ v)).mp (hδ v)
  change finiteCoordinateReduction A B r l2 t2 (f0 v + δ v) = _
  rw [map_add,hz,add_zero]
  exact hr0' v

end VasiuICM

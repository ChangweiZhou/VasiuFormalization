import RequestProject.Reuse.IdealNormalMorphismDefectReduction
import RequestProject.Reuse.IdealNormalMorphismCorrection

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t l2 t2 : Type*)
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "PB" => ((l → B) × (t → B))
local notation "P2B" => ((l2 → B) × (t2 → B))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)
local notation "Q2B" => LinearMap.range (idealNormalInclusion B J l2 t2)

theorem idealNormalMorphism_exists_reduction_lift [Fintype l] [Fintype t] [Fintype l2] [Fintype t2]
    (hrsurj : Function.Surjective r) (hIJ : Ideal.comap r J = I)
    (σ : A →+* A) (τ : B →+* B)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P) (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (DB : QB →ₛₗ[τ] PB) (FB : PB →ₛₗ[τ] PB) (D2B : Q2B →ₛₗ[τ] P2B) (F2B : P2B →ₛₗ[τ] P2B)
    (hD : ∀ q : Q, finiteCoordinateReduction A B r l t (D q) = DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (hF : ∀ v : P, finiteCoordinateReduction A B r l t (F v) = FB (finiteCoordinateReduction A B r l t v))
    (hD2 : ∀ q : Q2, finiteCoordinateReduction A B r l2 t2 (D2 q) = D2B (idealNormalSubmoduleReduction A B r I J l2 t2 hIJ q))
    (hF2 : ∀ v : P2, finiteCoordinateReduction A B r l2 t2 (F2 v) = F2B (finiteCoordinateReduction A B r l2 t2 v))
    (F1 : I →ₛₗ[σ] A)
    (hact : ∀ (a : I) (v : P), D (idealNormalSubmoduleScalarElement A I l t a v) = F1 a • F v)
    (hact2 : ∀ (a : I) (v : P2), D2 (idealNormalSubmoduleScalarElement A I l2 t2 a v) = F1 a • F2 v)
    (hgen : Submodule.span A (Set.range D) = ⊤) (e : I) (he : F1 e = 1)
    (hKD : idealModuleProduct A P2 (RingHom.ker r) ≤ (LinearMap.ker D2).map (LinearMap.range (idealNormalInclusion A I l2 t2)).subtype)
    (hKF : idealModuleProduct A P2 (RingHom.ker r) ≤ LinearMap.ker F2)
    (g : PB →ₗ[B] P2B) (gq : QB →ₗ[B] Q2B)
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hgD : ∀ q : QB, g (DB q) = D2B (gq q)) (hgF : ∀ v : PB, g (FB v) = F2B (g v)) :
    ∃ (f : P →ₗ[A] P2) (fq : Q →ₗ[A] Q2),
      (∀ q : Q, (fq q : P2) = f (q : P)) ∧
      f.comp D = D2.comp fq ∧ f.comp F = F2.comp f ∧
      ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) = g (finiteCoordinateReduction A B r l t v) := by
  have hgQ : ∀ v ∈ QB, g v ∈ Q2B := by
    intro v hv
    rw [← hg ⟨v,hv⟩]
    exact (gq ⟨v,hv⟩).property
  obtain ⟨f0,hr0,hQ0⟩ := idealNormalReduction_exists_lift A B r hrsurj I J l t l2 t2 hIJ g hgQ
  let fq0 : Q →ₗ[A] Q2 := (f0.comp (LinearMap.range (idealNormalInclusion A I l t)).subtype).codRestrict Q2 (fun q => hQ0 q q.property)
  have hfq0 : ∀ q : Q, (fq0 q : P2) = f0 (q : P) := fun q => rfl
  have hr0' : ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f0 v) = g (finiteCoordinateReduction A B r l t v) :=
    fun v => congrArg (fun m => m v) hr0
  have hη : ∀ v : P, (idealNormalTargetRepresentation A I σ l t P2 (D2.comp fq0) (F2.comp f0) -
      f0.comp (idealNormalGivenRepresentation A I σ l t D F)) v ∈ idealModuleProduct A P2 (RingHom.ker r) := by
    intro v
    rw [← finiteCoordinateReduction_kernel A B r l2 t2]
    exact idealNormalMorphismDefect_reduction_zero A B r I J l t l2 t2 hIJ σ τ D F D2 F2 DB FB D2B F2B
      hD hF hD2 hF2 f0 g fq0 gq hfq0 hg hr0' hgD hgF v
  obtain ⟨f,fq,hfq,hfd,hff,hk⟩ := idealNormalMorphism_exists_correction A I σ l t P2 F1 D F hact hgen
    Q2 (idealModuleProduct A P2 (RingHom.ker r))
    (fun a v => (idealNormalSubmoduleScalarElement A I l2 t2 a v).property)
    D2 F2 hact2 hKD hKF e he f0 fq0 hfq0 hη
  refine ⟨f,fq,hfq,hfd,hff,?_⟩
  intro v
  have hz := hk v
  rw [← finiteCoordinateReduction_kernel A B r l2 t2] at hz
  change finiteCoordinateReduction A B r l2 t2 (f v - f0 v) = 0 at hz
  rw [map_sub] at hz
  exact (sub_eq_zero.mp hz).trans (hr0' v)

end VasiuICM

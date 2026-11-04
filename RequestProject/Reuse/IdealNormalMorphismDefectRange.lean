import RequestProject.Reuse.IdealNormalMorphismDefectReduction
import RequestProject.Reuse.FiniteCoordinateKernelMembership

noncomputable section
namespace VasiuICM
variable (A B : Type*) [CommRing A] [CommRing B] (r : A →+* B)
  (I : Ideal A) (J : Ideal B) (l t l2 t2 : Type*) [Fintype l2] [Fintype t2]
local notation "P" => ((l → A) × (t → A))
local notation "P2" => ((l2 → A) × (t2 → A))
local notation "PB" => ((l → B) × (t → B))
local notation "P2B" => ((l2 → B) × (t2 → B))
local notation "Q" => LinearMap.range (idealNormalInclusion A I l t)
local notation "Q2" => LinearMap.range (idealNormalInclusion A I l2 t2)
local notation "QB" => LinearMap.range (idealNormalInclusion B J l t)
local notation "Q2B" => LinearMap.range (idealNormalInclusion B J l2 t2)

/-- The defect range follows from actual reduction diagrams and downstairs morphism laws. -/
theorem idealNormalMorphismDefect_mem_kernel_product (hIJ : Ideal.comap r J = I)
    (σ : A →+* A) (τ : B →+* B)
    (D : Q →ₛₗ[σ] P) (F : P →ₛₗ[σ] P) (D2 : Q2 →ₛₗ[σ] P2) (F2 : P2 →ₛₗ[σ] P2)
    (DB : QB →ₛₗ[τ] PB) (FB : PB →ₛₗ[τ] PB) (D2B : Q2B →ₛₗ[τ] P2B) (F2B : P2B →ₛₗ[τ] P2B)
    (hD : ∀ q : Q, finiteCoordinateReduction A B r l t (D q) = DB (idealNormalSubmoduleReduction A B r I J l t hIJ q))
    (hF : ∀ v : P, finiteCoordinateReduction A B r l t (F v) = FB (finiteCoordinateReduction A B r l t v))
    (hD2 : ∀ q : Q2, finiteCoordinateReduction A B r l2 t2 (D2 q) = D2B (idealNormalSubmoduleReduction A B r I J l2 t2 hIJ q))
    (hF2 : ∀ v : P2, finiteCoordinateReduction A B r l2 t2 (F2 v) = F2B (finiteCoordinateReduction A B r l2 t2 v))
    (f : P →ₗ[A] P2) (g : PB →ₗ[B] P2B) (fq : Q →ₗ[A] Q2) (gq : QB →ₗ[B] Q2B)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hr : ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) = g (finiteCoordinateReduction A B r l t v))
    (hgD : ∀ q : QB, g (DB q) = D2B (gq q)) (hgF : ∀ v : PB, g (FB v) = F2B (g v)) (v : P) :
    ((idealNormalTargetRepresentation A I σ l t P2 (D2.comp fq) (F2.comp f) -
      f.comp (idealNormalGivenRepresentation A I σ l t D F)) v) ∈
        idealModuleProduct A P2 (RingHom.ker r) := by
  have hz := idealNormalMorphismDefect_reduction_zero A B r I J l t l2 t2 hIJ σ τ
    D F D2 F2 DB FB D2B F2B hD hF hD2 hF2 f g fq gq hf hg hr hgD hgF v
  exact (finiteCoordinateReduction_mem_kernel_product A B r l2 t2 _).mpr hz

end VasiuICM

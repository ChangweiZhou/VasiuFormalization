import RequestProject.Reuse.IdealNormalReductionNaturality
import RequestProject.Reuse.IdealNormalMorphismCriterion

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

theorem idealNormalMorphismDefect_reduction_zero (hIJ : Ideal.comap r J = I)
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
    finiteCoordinateReduction A B r l2 t2
      ((idealNormalTargetRepresentation A I σ l t P2 (D2.comp fq) (F2.comp f) -
        f.comp (idealNormalGivenRepresentation A I σ l t D F)) v) = 0 := by
  have hd : finiteCoordinateReduction A B r l2 t2 (D2 (fq (idealNormalLeftLift A I l t v))) =
      finiteCoordinateReduction A B r l2 t2 (f (D (idealNormalLeftLift A I l t v))) := by
    rw [hD2,idealNormalSubmoduleReduction_natural A B r I J l t l2 t2 hIJ f g fq gq hf hg hr,
      hr,hD,hgD]
  have ht : finiteCoordinateReduction A B r l2 t2 (F2 (f (idealNormalRightProjection A l t v))) =
      finiteCoordinateReduction A B r l2 t2 (f (F (idealNormalRightProjection A l t v))) := by
    rw [hF2,hr,hr,hF,hgF]
  change finiteCoordinateReduction A B r l2 t2
    ((D2 (fq (idealNormalLeftLift A I l t v)) + F2 (f (idealNormalRightProjection A l t v))) -
      f (D (idealNormalLeftLift A I l t v) + F (idealNormalRightProjection A l t v))) = 0
  rw [map_sub,map_add,map_add,map_add,hd,ht,sub_self]

end VasiuICM

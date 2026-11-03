import RequestProject.Reuse.IdealNormalReductionSplitting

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

theorem idealNormalSubmoduleReduction_natural (hIJ : Ideal.comap r J = I)
    (f : P →ₗ[A] P2) (g : PB →ₗ[B] P2B) (fq : Q →ₗ[A] Q2) (gq : QB →ₗ[B] Q2B)
    (hf : ∀ q : Q, (fq q : P2) = f (q : P))
    (hg : ∀ q : QB, (gq q : P2B) = g (q : PB))
    (hr : ∀ v : P, finiteCoordinateReduction A B r l2 t2 (f v) = g (finiteCoordinateReduction A B r l t v))
    (q : Q) :
    idealNormalSubmoduleReduction A B r I J l2 t2 hIJ (fq q) =
      gq (idealNormalSubmoduleReduction A B r I J l t hIJ q) := by
  apply Subtype.ext
  rw [idealNormalSubmoduleReduction_coe,hf,hg,idealNormalSubmoduleReduction_coe]
  exact hr q

end VasiuICM

-- Native pushforward/base-open multiplication.
-- The Γ(S,V) actions are retained and explicitly read through A.hom.app V.
import RequestProject.Vasiu.OriginalDivisorGlobalMultiplication
import RequestProject.Vasiu.IdentityDivisorBaseSectionComplex

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual product over a base open, bilinear for its NATIVE pushforward
scalar structures, not for newly installed carrier-section actions. -/
def identityDivisorBaseProduct (m n : ℕ) (V : S.Opens) :
    Γ((pushforward A.hom).obj (A.identityDivisorModule m),V) →ₗ[Γ(S,V)]
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),V) →ₗ[Γ(S,V)]
        Γ((pushforward A.hom).obj (A.identityDivisorModule (m+n)),V) where
  toFun s :=
    { toFun := fun t => (A.identityDivisorBilinearProduct m n).app (A.hom ⁻¹ᵁ V) le_top s t
      map_add' := fun t z => ((A.identityDivisorBilinearProduct m n).app
        (A.hom ⁻¹ᵁ V) le_top s).map_add t z
      map_smul' := by
        intro r t
        exact ((A.identityDivisorBilinearProduct m n).app
          (A.hom ⁻¹ᵁ V) le_top s).map_smul (A.hom.app V r) t }
  map_add' := by
    intro s t
    ext z
    exact LinearMap.congr_fun ((A.identityDivisorBilinearProduct m n).app
      (A.hom ⁻¹ᵁ V) le_top |>.map_add s t) z
  map_smul' := by
    intro r s
    ext t
    exact LinearMap.congr_fun ((A.identityDivisorBilinearProduct m n).app
      (A.hom ⁻¹ᵁ V) le_top |>.map_smul (A.hom.app V r) s) t

@[simp] theorem identityDivisorBaseProduct_apply (m n : ℕ) (V : S.Opens)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),V))
    (t : Γ((pushforward A.hom).obj (A.identityDivisorModule n),V)) :
    A.identityDivisorBaseProduct m n V s t =
      (A.identityDivisorBilinearProduct m n).app (A.hom ⁻¹ᵁ V) le_top
        (s : Γ(A.identityDivisorModule m,A.hom ⁻¹ᵁ V))
        (t : Γ(A.identityDivisorModule n,A.hom ⁻¹ᵁ V)) := rfl

/-- Restriction is the actual pushforward presheaf restriction in every
factor; proof inequalities are irrelevant, while scalar actions are unchanged. -/
theorem identityDivisorBaseProduct_restrict (m n : ℕ)
    {V W : S.Opens} (h : V ≤ W)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),W))
    (t : Γ((pushforward A.hom).obj (A.identityDivisorModule n),W)) :
    ((pushforward A.hom).obj (A.identityDivisorModule (m+n))).presheaf.map (homOfLE h).op
      (A.identityDivisorBaseProduct m n W s t) =
    A.identityDivisorBaseProduct m n V
      (((pushforward A.hom).obj (A.identityDivisorModule m)).presheaf.map (homOfLE h).op s)
      (((pushforward A.hom).obj (A.identityDivisorModule n)).presheaf.map (homOfLE h).op t) := by
  exact (A.identityDivisorBilinearProduct m n).naturality
    (show A.hom ⁻¹ᵁ V ≤ A.hom ⁻¹ᵁ W from fun x hx => h hx) le_top s t

/-- Products preserve the literal base constant 1. -/
theorem identityDivisorBaseProduct_one (m n : ℕ) (V : S.Opens) :
    A.identityDivisorBaseProduct m n V
      (A.identityDivisorBaseConstants m V 1) (A.identityDivisorBaseConstants n V 1) =
    A.identityDivisorBaseConstants (m+n) V 1 := by
  change (A.identityDivisorBilinearProduct m n).app (A.hom ⁻¹ᵁ V) le_top
    (Hom.app (A.unitToIdentityDivisor m) (A.hom ⁻¹ᵁ V) (A.hom.app V 1))
    (Hom.app (A.unitToIdentityDivisor n) (A.hom ⁻¹ᵁ V) (A.hom.app V 1)) =
      Hom.app (A.unitToIdentityDivisor (m+n)) (A.hom ⁻¹ᵁ V) (A.hom.app V 1)
  simp only [map_one]
  exact A.identityDivisorBilinearProduct_unit m n (A.hom ⁻¹ᵁ V)

/-- All base constants multiply with their actual coefficient product. -/
theorem identityDivisorBaseProduct_constants (m n : ℕ) (V : S.Opens) (a b : Γ(S,V)) :
    A.identityDivisorBaseProduct m n V
      (A.identityDivisorBaseConstants m V a) (A.identityDivisorBaseConstants n V b) =
      A.identityDivisorBaseConstants (m+n) V (a*b) := by
  have hc (k : ℕ) (c : Γ(S,V)) : A.identityDivisorBaseConstants k V c =
      c • A.identityDivisorBaseConstants k V 1 := by
    simpa only [smul_eq_mul,mul_one] using!
      (A.identityDivisorBaseConstants k V).map_smul c (1 : Γ(S,V))
  rw [hc m a,hc n b,hc (m+n) (a*b)]
  simp only [_root_.map_smul,LinearMap.smul_apply,A.identityDivisorBaseProduct_one,smul_smul,mul_comm]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseProduct
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorBaseProduct_constants

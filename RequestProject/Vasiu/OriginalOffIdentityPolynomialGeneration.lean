import RequestProject.Vasiu.IdentityDivisorOffIdentityCoordinate
import RequestProject.Vasiu.LocalizedNativeLeadingFiltration
import RequestProject.Vasiu.OriginalNativeLeadingProduct

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- One actual filtration step, using its actual leading kernel and a
specified leading-one section. No basis or expression formalism is required. -/
theorem identityDivisorOffIdentityCoordinate_mem_step
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (T : Subring Γ(A.carrier,W))
    (hscalar : ∀ a : Γ(S,⊤), (A.hom.appLE ⊤ W (by simp)).hom a ∈ T)
    (n : ℕ) (p : Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤))
    (hp : A.identityDivisorLeadingCoefficient (n+1) U ⟨⊤,isAffineOpen_top S⟩
      le_top hpre (ξ (n+1)) p = 1)
    (hpT : A.identityDivisorOffIdentityCoordinate (n+1) W hW p ∈ T)
    (hprev : ∀ v : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤),
      A.identityDivisorOffIdentityCoordinate n W hW v ∈ T)
    (s : Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤)) :
    A.identityDivisorOffIdentityCoordinate (n+1) W hW s ∈ T := by
  let f := A.identityDivisorLeadingCoefficient (n+1) U ⟨⊤,isAffineOpen_top S⟩
    le_top hpre (ξ (n+1))
  have hk : LinearMap.ker f = LinearMap.range (A.identityDivisorBaseOrderMap (Nat.le_succ n)) :=
    A.identityDivisorLeadingCoefficient_ker n U ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI (ξ n) (hξ n) (ξ (n+1)) (hξ (n+1)) (he n) (he (n+1))
  have hzero : s - f s • p ∈ LinearMap.ker f := by
    change f (s - f s • p) = 0
    rw [map_sub,_root_.map_smul,hp,smul_eq_mul,mul_one,sub_self]
  rw [hk] at hzero
  obtain ⟨v,hv⟩ := hzero
  have hs : s = A.identityDivisorBaseOrderMap (Nat.le_succ n) v + f s • p := by
    rw [hv]
    abel
  rw [hs,A.identityDivisorOffIdentityCoordinate_add,
    A.identityDivisorOffIdentityCoordinate_order,A.identityDivisorOffIdentityCoordinate_smul]
  exact T.add_mem (hprev v) (T.mul_mem (hscalar _) hpT)

/-- Every pole order has polynomial coordinates in the TWO ORIGINAL
normalized functions. Actual structural coefficients and original products
are retained; no affineness of W and no graded associativity are assumed. -/
theorem identityDivisorOffIdentityCoordinate_mem_subring
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (hfil : HasNativeLeadingFiltration A U hpre ξ)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    (W : A.carrier.Opens) (hW : ∀ p ∈ W, p ∉ Set.range A.one.base)
    (T : Subring Γ(A.carrier,W))
    (hscalar : ∀ a : Γ(S,⊤), (A.hom.appLE ⊤ W (by simp)).hom a ∈ T)
    (hxT : A.identityDivisorOffIdentityCoordinate 2 W hW x ∈ T)
    (hyT : A.identityDivisorOffIdentityCoordinate 3 W hW y ∈ T)
    (n : ℕ) (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
    A.identityDivisorOffIdentityCoordinate n W hW s ∈ T := by
  have hpos : ∀ n : ℕ, 0 < n →
      ∀ s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤),
        A.identityDivisorOffIdentityCoordinate n W hW s ∈ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn s
      by_cases h1 : n = 1
      · subst n
        obtain ⟨a,rfl⟩ := hconst.2 s
        rw [A.identityDivisorOffIdentityCoordinate_constants]
        exact hscalar a
      by_cases h2 : n = 2
      · subst n
        exact A.identityDivisorOffIdentityCoordinate_mem_step U hpre t hI ξ hξ he
          W hW T hscalar 1 x hx hxT (ih 1 (by omega) (by omega)) s
      by_cases h3 : n = 3
      · subst n
        exact A.identityDivisorOffIdentityCoordinate_mem_step U hpre t hI ξ hξ he
          W hW T hscalar 2 y hy hyT (ih 2 (by omega) (by omega)) s
      have hn4 : 4 ≤ n := by omega
      obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2 + (k+2) := ⟨n-4,by omega⟩
      subst n
      obtain ⟨z,hz⟩ := (hfil (k+1) (by omega)).1 (1 : Γ(S,⊤))
      let p := A.identityDivisorBaseProduct 2 (k+2) ⊤ x z
      have hp : A.identityDivisorLeadingCoefficient (2+(k+2)) U
          ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ (2+(k+2))) p = 1 := by
        dsimp only [p]
        rw [A.identityDivisorBaseProduct_leadingCoefficient 2 (k+2) U
          ⟨⊤,isAffineOpen_top S⟩ le_top hpre t ht
          (ξ 2) (hξ 2) (ξ (k+2)) (hξ (k+2))
          (ξ (2+(k+2))) (hξ (2+(k+2))) (he 2) (he (k+2)) (he (2+(k+2)))]
        rw [hx,hz,one_mul]
      have hpT : A.identityDivisorOffIdentityCoordinate (2+(k+2)) W hW p ∈ T := by
        dsimp only [p]
        rw [A.identityDivisorOffIdentityCoordinate_product]
        exact T.mul_mem hxT (ih (k+2) (by omega) (by omega) z)
      exact A.identityDivisorOffIdentityCoordinate_mem_step U hpre t hI ξ hξ he
        W hW T hscalar (2+(k+1)) p hp hpT
        (ih (2+(k+1)) (by omega) (by omega)) s
  by_cases hn : 0 < n
  · exact hpos n hn s
  · have hn0 : n = 0 := by omega
    subst n
    have hh := hpos 1 (by omega)
      (A.identityDivisorBaseOrderMap (show 0 ≤ 1 by omega) s)
    rwa [A.identityDivisorOffIdentityCoordinate_order] at hh

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOffIdentityCoordinate_mem_step
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOffIdentityCoordinate_mem_subring

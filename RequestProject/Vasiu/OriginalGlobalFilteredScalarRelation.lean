import RequestProject.Vasiu.OriginalLocalFilteredScalarRelation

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

/-- Restrict the PRODUCED native filtered relation to the original Cartier
chart and evaluate it. Scalar transport is the actual appLE structural map;
no local-section relation or cubic equation is supplied as a premise. -/
theorem exists_identityDivisor_global_filtered_scalar_relation
    (hconst : Function.Bijective (A.identityDivisorBaseConstants 1 ⊤))
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : (k : ℕ) → Γ((A.one.ker ^ k).toModules,U.1))
    (hξ : ∀ k, IsFrameOn (ξ k) U.1)
    (he : ∀ k, Hom.app (A.one.ker ^ k).toModulesι U.1 (ξ k) = t^k)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1) :
    ∃ a1 a2 a3 a4 a6 : Γ(S,⊤),
      let ρ := (A.hom.appLE ⊤ U.1 (by simp)).hom
      let X := A.identityDivisorFrameCoefficient 2 U.1 (ξ 2)
        ((A.identityDivisorModule 2).presheaf.map (homOfLE le_top).op x)
      let Y := A.identityDivisorFrameCoefficient 3 U.1 (ξ 3)
        ((A.identityDivisorModule 3).presheaf.map (homOfLE le_top).op y)
      Y^2 - X^3 = (((ρ a6 * t^6 + ρ a4 * (t^4 * X)) +
        ρ a3 * (t^3 * Y)) + ρ a2 * (t^2 * X^2)) + ρ a1 * (t * (X*Y)) := by
  obtain ⟨a6,a4,a3,a2,a1,hrel⟩ := A.exists_identityDivisor_filtered_weierstrass_relation
    hconst U hpre t ht hI ξ hξ he x y hx hy
  let r (n : ℕ) (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      Γ(A.identityDivisorModule n,U.1) :=
    (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op s
  have radd (n : ℕ) (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (s+z) = r n s + r n z := map_add _ _ _
  have rsub (n : ℕ) (s z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (s-z) = r n s - r n z := map_sub _ _ _
  have rsmul (n : ℕ) (a : Γ(S,⊤))
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r n (a • s) = (A.hom.appLE ⊤ U.1 (by simp)).hom a • r n s :=
    (A.identityDivisorModule n).map_smul (homOfLE le_top) (A.hom.appTop.hom a) s
  have rprod (m n : ℕ)
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤))
      (z : Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)) :
      r (m+n) (A.identityDivisorBaseProduct m n ⊤ s z) =
      (A.identityDivisorBilinearProduct m n).app U.1 le_top (r m s) (r n z) :=
    (A.identityDivisorBilinearProduct m n).naturality le_top le_top s z
  have rord {m n : ℕ} (h : m ≤ n)
      (s : Γ((pushforward A.hom).obj (A.identityDivisorModule m),⊤)) :
      r n (A.identityDivisorBaseOrderMap h s) =
        Hom.app (A.identityDivisorOrderMap h) U.1 (r m s) := by
    exact (ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.identityDivisorOrderMap h)).naturality
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op) s).symm
  have rconst (n : ℕ) : r n (A.identityDivisorBaseConstants n ⊤ 1) =
      Hom.app (A.unitToIdentityDivisor n) U.1 (1 : Γ(A.carrier,U.1)) := by
    change (A.identityDivisorModule n).presheaf.map (homOfLE le_top).op
      (Hom.app (A.unitToIdentityDivisor n) ⊤ (A.hom.appTop 1)) = _
    rw [map_one]
    have hn := ConcreteCategory.congr_hom
      ((Hom.mapPresheaf (A.unitToIdentityDivisor n)).naturality
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op) (1 : Γ(A.carrier,⊤))
    change Hom.app (A.unitToIdentityDivisor n) U.1
      (A.carrier.presheaf.map (homOfLE le_top).op (1 : Γ(A.carrier,⊤))) = _ at hn
    simpa only [map_one] using! hn.symm
  have hlocal := congrArg (r 6) hrel
  simp only [radd,rsub,rsmul,rord,rconst] at hlocal
  simp only [rprod 3 3,rprod 2 4,rprod 2 2,rprod 2 3] at hlocal
  refine ⟨a1,a2,a3,a4,a6,?_⟩
  exact A.identityDivisor_local_filtered_scalar_relation U t ht ξ hξ he
    (r 2 x) (r 3 y) a1 a2 a3 a4 a6 hlocal

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_global_filtered_scalar_relation

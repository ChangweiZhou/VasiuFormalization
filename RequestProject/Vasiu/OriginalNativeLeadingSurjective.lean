-- Actual native leading-coefficient surjectivity and adjacent quotient
-- identification, using the PRODUCED global leading-one section and kernel.
import RequestProject.Vasiu.OriginalGlobalLeadingOne
import RequestProject.Vasiu.OriginalDivisorNativeLeadingCoefficient
import RequestProject.Vasiu.OriginalFieldDivisorOrderQuotient
import Mathlib.LinearAlgebra.Isomorphisms

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
  (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
  (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
  (z : Γ(A.identityPrincipalPartsModule 1,⊤))
  (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
    Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
  {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
  (hcover : (⨆ i, (U i).1) = ⊤)
  (w : A.PrincipalPartsCechWitness 1 ⊤ (fun i => (U i).1) (fun _ => le_top) z)

include η hη z hz U hcover w in
theorem identityDivisor_nativeLeadingCoefficient_surjective
    (n : ℕ) (hn : 0 < n) {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (t : Γ(A.carrier,O.1)) (hI : A.one.ker.ideal O = Ideal.span {t})
    (ξ1 : Γ((A.one.ker ^ (1 : ℕ)).toModules,O.1))
    (ξN : Γ((A.one.ker ^ (n+1)).toModules,O.1)) (hξNframe : IsFrameOn ξN O.1)
    (hξ1 : Hom.app (A.one.ker ^ (1 : ℕ)).toModulesι O.1 ξ1 = t)
    (hξN : Hom.app (A.one.ker ^ (n+1)).toModulesι O.1 ξN = t^(n+1)) :
    Function.Surjective (A.identityDivisorLeadingCoefficient (n+1) O
      ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξN) := by
  obtain ⟨s,hs⟩ := A.exists_identityDivisor_global_leadingCoefficient_one
    O hpre η hη z hz U hcover w n hn b t hI ξ1 ξN hξNframe hξ1 hξN
  let f := A.identityDivisorLeadingCoefficient (n+1) O ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξN
  let sN : Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) := s
  have hf : f sN = 1 := hs
  intro a
  refine ⟨a • sN,?_⟩
  change f (a • sN) = a
  rw [_root_.map_smul,hf]
  exact mul_one a

include η hη z hz U hcover w in
/-- The literal native adjacent H0 quotient is identified with Γ(S,top) by
its actual leading coefficient. Neither the isomorphism nor a generator is
supplied as a hypothesis. -/
theorem exists_identityDivisor_adjacent_quotient_leading_equiv
    (n : ℕ) (hn : 0 < n) {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (t : Γ(A.carrier,O.1)) (hI : A.one.ker.ideal O = Ideal.span {t})
    (ξ1 : Γ((A.one.ker ^ (1 : ℕ)).toModules,O.1))
    (ξn : Γ((A.one.ker ^ n).toModules,O.1)) (hξnframe : IsFrameOn ξn O.1)
    (ξN : Γ((A.one.ker ^ (n+1)).toModules,O.1)) (hξNframe : IsFrameOn ξN O.1)
    (hξ1 : Hom.app (A.one.ker ^ (1 : ℕ)).toModulesι O.1 ξ1 = t)
    (hξn : Hom.app (A.one.ker ^ n).toModulesι O.1 ξn = t^n)
    (hξN : Hom.app (A.one.ker ^ (n+1)).toModulesι O.1 ξN = t^(n+1)) :
    ∃ E : (Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤) ⧸
        LinearMap.range (A.identityDivisorBaseOrderMap (Nat.le_succ n))) ≃ₗ[Γ(S,⊤)] Γ(S,⊤),
      ∀ s : Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),⊤),
        E (Submodule.Quotient.mk s) =
          A.identityDivisorLeadingCoefficient (n+1) O ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξN s := by
  let f := A.identityDivisorLeadingCoefficient (n+1) O ⟨⊤,isAffineOpen_top S⟩ le_top hpre ξN
  have hf : Function.Surjective f := A.identityDivisor_nativeLeadingCoefficient_surjective
    O hpre η hη z hz U hcover w n hn b t hI ξ1 ξN hξNframe hξ1 hξN
  have hk : LinearMap.ker f = LinearMap.range (A.identityDivisorBaseOrderMap (Nat.le_succ n)) :=
    A.identityDivisorLeadingCoefficient_ker n O ⟨⊤,isAffineOpen_top S⟩ le_top hpre
      t hI ξn hξnframe ξN hξNframe hξn hξN
  let e := Submodule.quotEquivOfEq (LinearMap.range (A.identityDivisorBaseOrderMap (Nat.le_succ n)))
    (LinearMap.ker f) hk.symm
  refine ⟨e.trans (f.quotKerEquivOfSurjective hf),?_⟩
  intro s
  change f.quotKerEquivOfSurjective hf (e (Submodule.Quotient.mk s)) = f s
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_adjacent_quotient_leading_equiv

-- A genuine global higher-pole section with
-- leading coefficient ONE, produced by actual PP extension and primitive
-- boundary correction. No relative-H1 or leading-surjectivity assumption.
import RequestProject.Vasiu.OriginalDivisorCorrectionLeadingOne
import RequestProject.Vasiu.IdentityPrincipalPartsWholePreimage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Opposite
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
theorem exists_identityDivisor_global_leadingCoefficient_one
    (n : ℕ) (hn : 0 < n) {κ : Type v}
    (b : Module.Basis κ Γ(S,⊤)
      (baseSections A.hom (A.identityPrincipalPartsModule (n+1)) ⊤))
    (t : Γ(A.carrier,O.1)) (hI : A.one.ker.ideal O = Ideal.span {t})
    (ξ1 : Γ((A.one.ker ^ (1 : ℕ)).toModules,O.1))
    (ξN : Γ((A.one.ker ^ (n+1)).toModules,O.1)) (hξNframe : IsFrameOn ξN O.1)
    (hξ1 : Hom.app (A.one.ker ^ (1 : ℕ)).toModulesι O.1 ξ1 = t)
    (hξN : Hom.app (A.one.ker ^ (n+1)).toModulesι O.1 ξN = t^(n+1)) :
    ∃ s : Γ(A.identityDivisorModule (n+1),⊤),
      IdentityChart.augmentationRingHom A.one O ⟨⊤,isAffineOpen_top S⟩ hpre
        (A.identityDivisorFrameCoefficient (n+1) O.1 ξN
          ((A.identityDivisorModule (n+1)).presheaf.map (homOfLE le_top).op s)) = 1 := by
  let θ : Γ(A.identityDivisorModule (n+1),O.1) := dualFrame ξN hξNframe
  have hθ : A.identityDivisorFrameCoefficient (n+1) O.1 ξN θ = 1 :=
    dualFrame_eval_frame ξN hξNframe
  let P := A.identityPrincipalPartsModule (n+1)
  let L := A.identityDivisorModule (n+1)
  let i : O.1 ⟶ (⊤ : A.carrier.Opens) := homOfLE le_top
  have hres : Function.Bijective (P.presheaf.map i.op) :=
    A.identityPrincipalParts_restriction_bijective ⊤ O.1 le_top hpre (n+1)
  obtain ⟨p,hp⟩ := hres.2 (Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1 θ)
  obtain ⟨r,s,hs⟩ := A.exists_identityDivisor_global_lift_after_orderOne_correction
    O hpre η hη z hz U hcover w n b (show baseSections A.hom P ⊤ from p)
  let c0 : Γ(A.carrier,⊤) := (A.hom.appLE ⊤ ⊤ (by simp)).hom r
  let c : Γ(A.carrier,O.1) := A.carrier.presheaf.map i.op c0
  have hs' : Hom.app (A.identityPrincipalPartsProjection (n+1)) ⊤ s =
      p - c0 • Hom.app (A.identityPrincipalPartsPoleOrderMap n) ⊤ z := hs
  have hpole : P.presheaf.map i.op
      (Hom.app (A.identityPrincipalPartsPoleOrderMap n) ⊤ z) =
      Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1
        (Hom.app (A.identityDivisorPoleOrderMap n) O.1 η) := by
    have hnat := ConcreteCategory.congr_hom
      ((A.identityPrincipalPartsPoleOrderMap n).mapPresheaf.naturality i.op) z
    have he := congrArg
      (fun k : A.identityDivisorModule 1 ⟶ A.identityPrincipalPartsModule (n+1) =>
        Hom.app k O.1 η) (A.identityPrincipalPartsProjection_comp_poleOrderMap n)
    change Hom.app (A.identityPrincipalPartsPoleOrderMap n) O.1
        (Hom.app (A.identityPrincipalPartsProjection 1) O.1 η) =
      Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1
        (Hom.app (A.identityDivisorPoleOrderMap n) O.1 η) at he
    exact hnat.symm.trans ((congrArg
      (fun q => Hom.app (A.identityPrincipalPartsPoleOrderMap n) O.1 q) hz).trans he)
  have hrestrict := congrArg (fun q => P.presheaf.map i.op q) hs'
  dsimp only at hrestrict
  rw [_root_.map_sub,P.map_smul,hp,hpole] at hrestrict
  have hnatπ := ConcreteCategory.congr_hom
    ((A.identityPrincipalPartsProjection (n+1)).mapPresheaf.naturality i.op) s
  have hπ : Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1
      (L.presheaf.map i.op s) =
      Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1 θ -
        c • Hom.app (A.identityPrincipalPartsProjection (n+1)) O.1
          (Hom.app (A.identityDivisorPoleOrderMap n) O.1 η) :=
    hnatπ.trans hrestrict
  refine ⟨s,?_⟩
  exact A.identityDivisor_corrected_principalPart_leading_one n hn O
    ⟨⊤,isAffineOpen_top S⟩ hpre t hI ξ1 ξN hξ1 hξN η θ
    (L.presheaf.map i.op s) hθ c hπ

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_global_leadingCoefficient_one

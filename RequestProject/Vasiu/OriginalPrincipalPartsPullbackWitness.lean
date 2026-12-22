import RequestProject.Vasiu.OriginalPrincipalPartsMatchedPullbackIso
import RequestProject.Vasiu.OriginalPrincipalPartsCechWitness
import RequestProject.Vasiu.PullbackUnitSectionReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Transport THIS actual source witness, with literal
local lifts and ring pullbacks of overlap functions. No new unrelated witness
is chosen; no global principal-part nonvanishing is asserted. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ArithCoh.SheafCoh
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem PrincipalPartsCechWitness.exists_matched_pullback
    (n : ℕ) {ι : Type u} (U : ι → A.carrier.Opens)
    (z : Γ(A.identityPrincipalPartsModule n,⊤))
    (w : A.PrincipalPartsCechWitness n ⊤ U (fun _ => le_top) z)
    (E : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n)
    (J : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityPrincipalPartsModule n) ≅ (A.baseChange g).identityPrincipalPartsModule n)
    (hunit : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.unitToIdentityDivisor n) ≫ E.hom =
      (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
        (A.baseChange g).unitToIdentityDivisor n)
    (hprojection : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.identityPrincipalPartsProjection n) ≫ J.hom =
      E.hom ≫ (A.baseChange g).identityPrincipalPartsProjection n) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    ∃ w' : B.PrincipalPartsCechWitness n ⊤ (fun i => f ⁻¹ᵁ U i)
        (fun _ => le_top) (Hom.app J.hom ⊤ (pullbackLocalSection f z)),
      (∀ i, w'.localLift i = Hom.app E.hom (f ⁻¹ᵁ U i)
        (pullbackLocalSection f (w.localLift i))) ∧
      (∀ i j, w'.overlap i j = (f.app (U i ⊓ U j)).hom (w.overlap i j)) := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  let V := fun i => f ⁻¹ᵁ U i
  let b : ∀ i, Γ(B.identityDivisorModule n,V i) := fun i =>
    Hom.app E.hom (V i) (pullbackLocalSection f (w.localLift i))
  let c : ∀ i j, Γ(B.carrier,V i ⊓ V j) := fun i j =>
    (f.app (U i ⊓ U j)).hom (w.overlap i j)
  have hres {M : A.carrier.Modules} {N : B.carrier.Modules}
      (φ : (Scheme.Modules.pullback f).obj M ⟶ N)
      {V₁ V₂ : A.carrier.Opens} (h : V₂ ≤ V₁) (s : Γ(M,V₁)) :
      Hom.app φ (f ⁻¹ᵁ V₂) (pullbackLocalSection f
        (M.presheaf.map (homOfLE h).op s)) =
      N.presheaf.map (homOfLE (f.preimage_mono h)).op
        (Hom.app φ (f ⁻¹ᵁ V₁) (pullbackLocalSection f s)) := by
    rw [← map_homOfLE_pullbackLocalSection]
    exact moduleHom_app_restrict φ (f.preimage_mono h) _
  have hb (i : ι) : Hom.app (B.identityPrincipalPartsProjection n) (V i) (b i) =
      (B.identityPrincipalPartsModule n).presheaf.map (homOfLE le_top).op
        (Hom.app J.hom ⊤ (pullbackLocalSection f z)) := by
    have h := congrArg (fun μ => Hom.app μ (V i)
      (pullbackLocalSection f (w.localLift i))) hprojection
    change Hom.app J.hom (V i)
        (Hom.app ((Scheme.Modules.pullback f).map (A.identityPrincipalPartsProjection n))
          (V i) (pullbackLocalSection f (w.localLift i))) =
      Hom.app (B.identityPrincipalPartsProjection n) (V i) (b i) at h
    rw [← pullbackLocalSection_app,w.projection] at h
    exact h.symm.trans (hres J.hom (show U i ≤ ⊤ from le_top) z)
  have hc (i j : ι) : Hom.app (B.unitToIdentityDivisor n) (V i ⊓ V j) (c i j) =
      (B.identityDivisorModule n).presheaf.map (homOfLE inf_le_left).op (b i) -
      (B.identityDivisorModule n).presheaf.map (homOfLE inf_le_right).op (b j) := by
    have h := congrArg (fun μ => Hom.app μ (f ⁻¹ᵁ (U i ⊓ U j))
      (pullbackLocalSection (L := (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) f
        (w.overlap i j : Γ((SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules),
          U i ⊓ U j)))) hunit
    change Hom.app E.hom (f ⁻¹ᵁ (U i ⊓ U j))
        (Hom.app ((Scheme.Modules.pullback f).map (A.unitToIdentityDivisor n))
          (f ⁻¹ᵁ (U i ⊓ U j)) (pullbackLocalSection (L := (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) f (w.overlap i j : Γ((SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules),U i ⊓ U j)))) =
      Hom.app (B.unitToIdentityDivisor n) (f ⁻¹ᵁ (U i ⊓ U j))
        (Hom.app (pullbackUnitIso f).hom (f ⁻¹ᵁ (U i ⊓ U j))
          (pullbackLocalSection (L := (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules)) f (w.overlap i j : Γ((SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules),U i ⊓ U j)))) at h
    rw [← pullbackLocalSection_app,
      pullbackUnitIso_hom_app_pullbackLocalSection,w.difference,
      pullbackLocalSection_sub,map_sub] at h
    exact h.symm.trans (congrArg₂ (fun x y => x - y)
      (hres E.hom (show U i ⊓ U j ≤ U i from inf_le_left) (w.localLift i))
      (hres E.hom (show U i ⊓ U j ≤ U j from inf_le_right) (w.localLift j)))
  refine ⟨⟨b,c,hb,hc,?_⟩,fun _ => rfl,fun _ _ => rfl⟩
  intro i j k
  apply B.unitToIdentityDivisor_app_injective n (V i ⊓ V j ⊓ V k)
  change Hom.app (B.unitToIdentityDivisor n) _
      (((Scheme.Modules.presheaf (SheafOfModules.unit B.carrier.ringCatSheaf : B.carrier.Modules)).map
        (homOfLE (triple_le₁₂ V i j k)).op (c i j)) +
       ((Scheme.Modules.presheaf (SheafOfModules.unit B.carrier.ringCatSheaf : B.carrier.Modules)).map
        (homOfLE (triple_le₂₃ V i j k)).op (c j k))) =
    Hom.app (B.unitToIdentityDivisor n) _
      ((Scheme.Modules.presheaf (SheafOfModules.unit B.carrier.ringCatSheaf : B.carrier.Modules)).map
        (homOfLE (triple_le₁₃ V i j k)).op (c i k))
  rw [map_add,moduleHom_app_restrict,moduleHom_app_restrict,
    moduleHom_app_restrict,hc i j,hc j k,hc i k]
  simp only [map_sub,moduleRestriction_comp]
  abel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.exists_matched_pullback

import RequestProject.Vasiu.OriginalDivisorHomCancellation
import RequestProject.Vasiu.OriginalDivisorFiltrationMaps
import RequestProject.Vasiu.OriginalPrincipalPartsMatchedPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual pole filtration commutes with arbitrary base change, for any
chosen divisor comparisons preserving the actual effective-unit maps.
No flatness of the base morphism and no categorical epimorphism assertion
for the effective section are used. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S T : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom] (g : T ⟶ S)

theorem identityDivisorOrderMap_pullback_compatibility
    {m n : ℕ} (h : m ≤ n)
    (Jm : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityDivisorModule m) ≅ (A.baseChange g).identityDivisorModule m)
    (Jn : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
      (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n)
    (hm : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.unitToIdentityDivisor m) ≫ Jm.hom =
      (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
        (A.baseChange g).unitToIdentityDivisor m)
    (hn : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.unitToIdentityDivisor n) ≫ Jn.hom =
      (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
        (A.baseChange g).unitToIdentityDivisor n) :
    (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
      (A.identityDivisorOrderMap h) ≫ Jn.hom =
      Jm.hom ≫ (A.baseChange g).identityDivisorOrderMap h := by
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let F := Scheme.Modules.pullback f
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  let C : B.identityDivisorModule m ⟶ B.identityDivisorModule n :=
    Jm.inv ≫ F.map (A.identityDivisorOrderMap h) ≫ Jn.hom
  have hc : C = B.identityDivisorOrderMap h := by
    apply B.identityDivisor_hom_ext_of_unit_comp m n
    rw [B.unitToIdentityDivisor_comp_orderMap]
    apply (cancel_epi (pullbackUnitIso f).hom).mp
    calc
      (pullbackUnitIso f).hom ≫ (B.unitToIdentityDivisor m ≫ C) =
          F.map (A.unitToIdentityDivisor m) ≫
            F.map (A.identityDivisorOrderMap h) ≫ Jn.hom := by
        dsimp only [C]
        rw [← Category.assoc (pullbackUnitIso f).hom (B.unitToIdentityDivisor m),
          ← hm]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl
      _ = F.map (A.unitToIdentityDivisor m ≫ A.identityDivisorOrderMap h) ≫
          Jn.hom := by rw [Functor.map_comp, Category.assoc]
      _ = (pullbackUnitIso f).hom ≫ B.unitToIdentityDivisor n := by
        rw [A.unitToIdentityDivisor_comp_orderMap]
        exact hn
  calc
    _ = Jm.hom ≫ C := by
      simp only [C, Category.assoc, Iso.hom_inv_id_assoc]
      rfl
    _ = _ := by rw [hc]

/-- The required comparisons and the actual filtration square are produced,
rather than supplied. Both comparisons retain their effective-unit square. -/
theorem exists_identityDivisorOrderMap_pullback_square
    {m n : ℕ} (h : m ≤ n) :
    ∃ (Jm : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityDivisorModule m) ≅ (A.baseChange g).identityDivisorModule m)
      (Jn : (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).obj
        (A.identityDivisorModule n) ≅ (A.baseChange g).identityDivisorModule n),
      ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.unitToIdentityDivisor m) ≫ Jm.hom =
        (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
          (A.baseChange g).unitToIdentityDivisor m) ∧
      ((Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.unitToIdentityDivisor n) ≫ Jn.hom =
        (pullbackUnitIso (CategoryTheory.Limits.pullback.fst A.hom g)).hom ≫
          (A.baseChange g).unitToIdentityDivisor n) ∧
      (Scheme.Modules.pullback (CategoryTheory.Limits.pullback.fst A.hom g)).map
        (A.identityDivisorOrderMap h) ≫ Jn.hom =
        Jm.hom ≫ (A.baseChange g).identityDivisorOrderMap h := by
  obtain ⟨Jm, _, hm, _⟩ := A.exists_identityPrincipalParts_matched_pullback_iso g m
  obtain ⟨Jn, _, hn, _⟩ := A.exists_identityPrincipalParts_matched_pullback_iso g n
  exact ⟨Jm, Jn, hm, hn,
    A.identityDivisorOrderMap_pullback_compatibility g h Jm Jn hm hn⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisorOrderMap_pullback_compatibility
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisorOrderMap_pullback_square

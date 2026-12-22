import RequestProject.Vasiu.OriginalPrincipalPartsCechRows
import RequestProject.Vasiu.PrincipalPartsSupportCechEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original support-cover rows with both projection
codomains identified with ACTUAL global principal parts. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalParts_support_rows (n : ℕ)
    {κ : Type u} (W : Option κ → A.carrier.Opens)
    (hoff : ∀ (i : κ) (Z : A.carrier.Opens), Z ≤ W (some i) →
      ∀ z : Γ(A.identityPrincipalPartsModule n,Z), z = 0)
    (hcover : iSup W = ⊤) (hpre : A.one ⁻¹ᵁ W none = ⊤)
    (haff : ∀ i, IsAffineOpen (W i))
    (hinter : ∀ i j, IsAffineOpen (W i ⊓ W j)) :
    let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let L := A.identityDivisorModule n
    let i0 := mapZero A.hom W (A.unitToIdentityDivisor n)
    let i1 := mapOne A.hom W (A.unitToIdentityDivisor n)
    let p0 := (A.identityPrincipalPartsSupportC0Equiv n W hoff hcover).symm.toLinearMap.comp
      (mapZero A.hom W (A.identityPrincipalPartsProjection n))
    let p1 := (A.identityPrincipalPartsSupportC1Equiv n W hoff hpre).symm.toLinearMap.comp
      (mapOne A.hom W (A.identityPrincipalPartsProjection n))
    Function.Injective i0 ∧ Function.Injective i1 ∧
    Function.Exact i0 p0 ∧ Function.Exact i1 p1 ∧
    Function.Surjective p0 ∧ Function.Surjective p1 ∧
    (differential A.hom L W).comp i0 = i1.comp (differential A.hom O W) ∧
    p1.comp (differential A.hom L W) = 0 := by
  classical
  dsimp only
  let O : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let L := A.identityDivisorModule n
  let P := A.identityPrincipalPartsModule n
  let E0 := A.identityPrincipalPartsSupportC0Equiv n W hoff hcover
  let E1 := A.identityPrincipalPartsSupportC1Equiv n W hoff hpre
  obtain ⟨hi0,he0,hp0⟩ := A.identityPrincipalParts_C0_row n W haff
  obtain ⟨hi1,he1,hp1⟩ := A.identityPrincipalParts_C1_row n W hinter
  refine ⟨hi0,hi1,?_,?_,E0.symm.surjective.comp hp0,E1.symm.surjective.comp hp1,?_,?_⟩
  · intro x
    constructor
    · intro hx
      apply (he0 x).mp
      exact E0.symm.injective (hx.trans (map_zero E0.symm).symm)
    · rintro ⟨a,rfl⟩
      change E0.symm (mapZero A.hom W (A.identityPrincipalPartsProjection n)
        (mapZero A.hom W (A.unitToIdentityDivisor n) a)) = 0
      rw [(he0 _).mpr ⟨a,rfl⟩,map_zero]
  · intro x
    constructor
    · intro hx
      apply (he1 x).mp
      exact E1.symm.injective (hx.trans (map_zero E1.symm).symm)
    · rintro ⟨a,rfl⟩
      change E1.symm (mapOne A.hom W (A.identityPrincipalPartsProjection n)
        (mapOne A.hom W (A.unitToIdentityDivisor n) a)) = 0
      rw [(he1 _).mpr ⟨a,rfl⟩,map_zero]
  · apply LinearMap.ext
    intro a
    exact (mapOne_differential A.hom W (A.unitToIdentityDivisor n) a).symm
  · apply LinearMap.ext
    intro a
    change E1.symm (mapOne A.hom W (A.identityPrincipalPartsProjection n)
      (differential A.hom L W a)) = 0
    have h := mapOne_differential A.hom W (A.identityPrincipalPartsProjection n) a
    rw [A.identityPrincipalParts_support_differential_eq_zero n W hoff] at h
    change mapOne A.hom W (A.identityPrincipalPartsProjection n)
      (differential A.hom L W a) = 0 at h
    rw [h,map_zero]

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalParts_support_rows

import RequestProject.Vasiu.OriginalDivisorEvaluationEpi

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace VasiuICM

/-- Adding a middle section preserves epimorphic two-section evaluation. -/
theorem epi_three_section_evaluation_of_outer_pair
    {X : Scheme.{u}} {M : X.Modules}
    (μ ν ω : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    [Epi (coprod.desc μ ω)] : Epi (coprod.desc μ (coprod.desc ν ω)) := by
  let j : ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⨿ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) ⟶
      ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⨿ ((SheafOfModules.unit X.ringCatSheaf : X.Modules) ⨿ (SheafOfModules.unit X.ringCatSheaf : X.Modules))) :=
    coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)
  apply epi_of_epi_fac (f := j) (h := coprod.desc μ ω)
  apply coprod.hom_ext <;> simp [j]

namespace AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The literal sections 1, inclusion(x), y evaluate epimorphically whenever
1,y do. This does not assert that the associated projective map is an embedding. -/
theorem identityDivisor_orderThree_evaluation_epi
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hpair : Epi (coprod.desc (A.unitToIdentityDivisor 3)
      (globalSectionHomEquiv (y : Γ(A.identityDivisorModule 3,⊤))))) :
    Epi (coprod.desc (A.unitToIdentityDivisor 3)
      (coprod.desc
        (globalSectionHomEquiv
          (A.identityDivisorBaseOrderMap (show 2 ≤ 3 by decide) x :
            Γ(A.identityDivisorModule 3,⊤)))
        (globalSectionHomEquiv (y : Γ(A.identityDivisorModule 3,⊤))))) := by
  letI := hpair
  exact epi_three_section_evaluation_of_outer_pair _ _ _

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- Same localized original family and same prescribed x,y; no new shrink and
no supplied generators. The three-section evaluation of L3 is an actual epi. -/
theorem exists_localized_orderThree_triple_evaluation_epi (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤)),
        HasPrescribedLowPoleBases B x y ∧
        Epi (coprod.desc (B.unitToIdentityDivisor 3)
          (coprod.desc
            (globalSectionHomEquiv
              (B.identityDivisorBaseOrderMap (show 2 ≤ 3 by decide) x :
                Γ(B.identityDivisorModule 3,⊤)))
            (globalSectionHomEquiv (y : Γ(B.identityDivisorModule 3,⊤))))) := by
  obtain ⟨V,hs,x,y,hbases,hpair⟩ := A.exists_localized_orderThree_evaluation_epi s
  exact ⟨V,hs,x,y,hbases,
    (A.baseChange V.1.ι).identityDivisor_orderThree_evaluation_epi x y hpair⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.epi_three_section_evaluation_of_outer_pair
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_triple_evaluation_epi

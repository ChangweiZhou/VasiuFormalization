import RequestProject.Vasiu.ProjectiveIdealFormalSectionsRingEquiv
import RequestProject.Vasiu.IdempotentUniqueLiftRingEquiv
import RequestProject.Vasiu.IdealPowerCompatibleIdempotentsUnique

/-! An actual level-zero thickening idempotent has a unique idempotent lift
in the NATIVE extended-ideal completion of ORIGINAL Γ. This is formal lifting
only, not a lift to Γ or henselian/étale algebraization. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

theorem idealPowerFamilyInclusion_self {R : Type u} [CommRing R]
    (a : Ideal R) {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) (n : ℕ) :
    idealPowerFamilyInclusion a p (le_refl n) = 𝟙 _ := by
  apply (cancel_mono (idealPowerFamilyInclusion a p (le_refl n))).mp
  simpa only [Category.id_comp] using!
    idealPowerFamilyInclusion_comp a p (le_refl n) (le_refl n)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] projectiveIdealOriginalSectionsAlgebra
variable (N : ℕ) (R : Type u) [CommRing R] [IsNoetherianRing R]
variable (I : (Proj (MvPolynomial.homogeneousSubmodule (Fin N) R)).IdealSheafData)
variable (a : Ideal R)

theorem projectiveIdealPowerCompatibleSections_idempotent_unique
    (e : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) 0,⊤))
    (he : IsIdempotentElem e) :
    ∃! t : projectiveIdealPowerCompatibleSectionsSubring N R I a,
      IsIdempotentElem t ∧ t.val 0 = e := by
  obtain ⟨z,hz,hbase,hcompat,huniq⟩ := idealPowerFamily_exists_compatible_idempotents a
    (I.subschemeι ≫ polynomialProjectiveStructure N R) e he
  let t : projectiveIdealPowerCompatibleSectionsSubring N R I a :=
    ⟨z,fun h => hcompat _ _ h⟩
  have ht : IsIdempotentElem t := by
    change t*t=t
    apply Subtype.ext
    funext n
    exact hz n
  have hzero : z 0 = e := by
    simpa [idealPowerFamilyInclusion_self] using! hbase 0
  refine ⟨t,⟨ht,hzero⟩,?_⟩
  intro x hx
  apply Subtype.ext
  exact idealPowerCompatibleIdempotents_ext a
    (I.subschemeι ≫ polynomialProjectiveStructure N R) x.val z
    (fun n => hx.1.map (projectiveIdealPowerCompatibleSectionsRingEvaluation N R I a n))
    hz (fun m n h => x.property h) hcompat (hx.2.trans hzero.symm)

theorem projectiveIdeal_existsUnique_formal_idempotent (hN : 0 < N)
    (e : Γ(idealPowerFamily a (I.subschemeι ≫ polynomialProjectiveStructure N R) 0,⊤))
    (he : IsIdempotentElem e) :
    ∃! x : AdicCompletion (a.map (algebraMap R Γ(I.subscheme,⊤))) Γ(I.subscheme,⊤),
      IsIdempotentElem x ∧
        (projectiveIdealCompletedRingSectionsHom N R I a x).val 0 = e :=
  idempotent_unique_lift_of_ringEquiv
    (projectiveIdealFormalSectionsRingEquiv N R I a hN)
    (projectiveIdealPowerCompatibleSectionsRingEvaluation N R I a 0) e
    (projectiveIdealPowerCompatibleSections_idempotent_unique N R I a e he)

end VasiuICM
#print axioms VasiuICM.projectiveIdealPowerCompatibleSections_idempotent_unique
#print axioms VasiuICM.projectiveIdeal_existsUnique_formal_idempotent

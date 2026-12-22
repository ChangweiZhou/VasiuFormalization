import RequestProject.Vasiu.AffineTargetRestrictionEventuallyClosed
import RequestProject.Vasiu.CoefficientClosedImmersionStageMonotonicity
import RequestProject.Vasiu.AffineCoefficientTargetCoverClosedImmersion

/-! Closed immersion of an actual qcqs finitely presented source morphism
is detected at ONE finite coefficient stage. Every target affine chart,
restriction, coefficient comparison and finite common stage is produced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

theorem quasiCompactTargetMap_eventually_closedImmersion
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiCompact q] [QuasiSeparated q]
    [IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf R)]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf E) := by
  classical
  letI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace q
  obtain ⟨s,hs,hcover⟩ :=
    (isCompact_iff_finite_and_eq_biUnion_affineOpens (U := (⊤ : Y.Opens))).mp
      (show IsCompact ((⊤ : Y.Opens) : Set Y) from isCompact_univ)
  letI := hs.fintype
  let U (i : s) : Y.Opens := i.1.1
  have hcov : (⨆ i, U i) = ⊤ := by
    simpa only [U,iSup_subtype] using! hcover.symm
  let XS (i : s) : Scheme := (f ⁻¹ᵁ U i).toScheme
  let YS (i : s) : Scheme := (U i).toScheme
  let ps (i : s) : XS i ⟶ Spec (.of D) := (f ⁻¹ᵁ U i).ι ≫ p
  let qs (i : s) : YS i ⟶ Spec (.of D) := (U i).ι ≫ q
  let fs (i : s) : XS i ⟶ YS i := f ∣_ U i
  let hfs (i : s) : fs i ≫ qs i = ps i := coefficientRestriction_over p q f hf (U i)
  have hi (i : s) : ∃ E : Subalgebra D R, E.FG ∧
      IsClosedImmersion (affineCoefficientBaseChangeMap (ps i) (qs i) (fs i) (hfs i) E) :=
    affineTargetRestriction_eventually_closedImmersion p q f hf (U i) i.1.2
  obtain ⟨E,hE0E,hE,hclosed⟩ := finite_coefficient_closedImmersions_common_stage
    XS YS ps qs fs hfs E0 hE0 hi
  refine ⟨E,hE0E,hE,?_⟩
  exact affineCoefficientBaseChangeMap_closedImmersion_of_target_cover p q f hf E U hcov hclosed

end VasiuICM
#print axioms VasiuICM.quasiCompactTargetMap_eventually_closedImmersion

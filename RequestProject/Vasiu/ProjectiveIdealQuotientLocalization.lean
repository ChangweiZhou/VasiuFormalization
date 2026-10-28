import RequestProject.Vasiu.ProjectiveIdealQuotientRestriction
import RequestProject.Vasiu.HomogeneousCubicOverlapOpenImmersion

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace VasiuICM
variable {A : Type u} [CommRing A] {σ : Type*}
  [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
  (I : (Proj 𝒜).IdealSheafData) {f g x : A} {d e : ℕ}
  (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e) (hx : x = f * g)

/-- The SAME quotient restriction for an actual projective ideal sheaf is
localization at the actual homogeneous ratio. This includes repeated chart
intersections by taking f to be an existing product; no quotient grading
or reducedness is presumed. -/
theorem projectiveIdealQuotientRestriction_isLocalization :
    letI := (projectiveIdealQuotientRestriction 𝒜 I hf hg hd he hx).toAlgebra
    IsLocalization.Away
      (Ideal.Quotient.mk (projectiveIdealChart 𝒜 I f hf hd)
        (Away.isLocalizationElem hf hg))
      (Away 𝒜 x ⧸ projectiveIdealChart 𝒜 I x
        (hx ▸ SetLike.mul_mem_graded hf hg) (lt_of_lt_of_le hd (Nat.le_add_right d e))) := by
  letI := (awayMap 𝒜 hg hx).toAlgebra
  letI : IsLocalization.Away (Away.isLocalizationElem hf hg) (Away 𝒜 x) :=
    Away.isLocalization_mul hf hg hx (Nat.ne_of_gt hd)
  exact quotientMap_isLocalizationAway_of_eq (Away.isLocalizationElem hf hg) (Away 𝒜 x)
    (projectiveIdealChart 𝒜 I f hf hd)
    (projectiveIdealChart 𝒜 I x (hx ▸ SetLike.mul_mem_graded hf hg) (lt_of_lt_of_le hd (Nat.le_add_right d e)))
    (projectiveIdealChart_map_awayMap 𝒜 I hf hg hd he hx).symm
    (Ideal.map_le_iff_le_comap.mp (projectiveIdealChart_map_awayMap 𝒜 I hf hg hd he hx).le)

/-- An actual localization equivalence with the literal quotient restriction
as its scalar readback, not an independently selected overlap ring. -/
theorem exists_projectiveIdealQuotientRestriction_localization_equiv :
    ∃ E : Localization.Away
        (Ideal.Quotient.mk (projectiveIdealChart 𝒜 I f hf hd)
          (Away.isLocalizationElem hf hg)) ≃+*
      (Away 𝒜 x ⧸ projectiveIdealChart 𝒜 I x
        (hx ▸ SetLike.mul_mem_graded hf hg) (lt_of_lt_of_le hd (Nat.le_add_right d e))),
      ∀ z : Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd,
        E (algebraMap (Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd)
          (Localization.Away (Ideal.Quotient.mk (projectiveIdealChart 𝒜 I f hf hd)
            (Away.isLocalizationElem hf hg))) z) =
        projectiveIdealQuotientRestriction 𝒜 I hf hg hd he hx z := by
  let Q := Away 𝒜 f ⧸ projectiveIdealChart 𝒜 I f hf hd
  let T := Away 𝒜 x ⧸ projectiveIdealChart 𝒜 I x
    (hx ▸ SetLike.mul_mem_graded hf hg) (lt_of_lt_of_le hd (Nat.le_add_right d e))
  let r : Q := Ideal.Quotient.mk _ (Away.isLocalizationElem hf hg)
  letI : Algebra Q T := (projectiveIdealQuotientRestriction 𝒜 I hf hg hd he hx).toAlgebra
  letI : IsLocalization.Away r T :=
    projectiveIdealQuotientRestriction_isLocalization 𝒜 I hf hg hd he hx
  let E := IsLocalization.algEquiv (Submonoid.powers r) (Localization.Away r) T
  exact ⟨E.toRingEquiv, fun z => E.commutes z⟩

end VasiuICM
#print axioms VasiuICM.projectiveIdealQuotientRestriction_isLocalization
#print axioms VasiuICM.exists_projectiveIdealQuotientRestriction_localization_equiv

import RequestProject.Vasiu.ProjectiveOverlapPulledCoordinate
import RequestProject.Vasiu.LaurentPoleCoefficient
import RequestProject.Vasiu.PushforwardHomSectionNaturality

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Pole extraction on ORIGINAL sections for an actual pushforward module Hom.
The coordinate inverse and restriction square are proved, not premises. The
pole relation is an intermediate input discharged by the actual numerator. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.ProjectiveLine

theorem originalOverlap_pole_extraction
    (K : Type u) [Field K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (g : X ⟶ P1Proj K)
    (T : (Scheme.Modules.pushforward g).obj sX.kaehler ⟶ (p1Struct K).kaehler)
    (n : ℕ) (hn : 0 < n)
    (s : Γ(sX.kaehler,g ⁻¹ᵁ U₀ K))
    (q : Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K))
    (hs : sX.kaehler.presheaf.map
      (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op s =
      (X.presheaf.map
        (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op
          (chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X))^n • q) :
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    ∃ p : Polynomial K,
      pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (U₀ K) s =
        chartPolynomialRingEquiv K 0 1 zero_ne_one_fin2 p •
          chartDifferentialGenerator K 0 1 zero_ne_one_fin2 ∧
      targetOverlapResidue K
        (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T
          (targetOverlap K) q) = p.coeff (n-1) := by
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  obtain ⟨p,hp⟩ := exists_chartDifferential_polynomialCoefficient K 0 1
    zero_ne_one_fin2
    (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T (U₀ K) s)
  refine ⟨p,hp,?_⟩
  have hq : q = g.app (targetOverlap K) ((overlapY K)^n) •
      (sX.kaehler.presheaf.map
        (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op s) := by
    rw [hs, smul_smul, pulledCoordinate_overlap_inverse_power, one_smul]
  rw [hq]
  letI : Module Γ(P1Proj K,targetOverlap K)
      Γ(sX.kaehler,g ⁻¹ᵁ targetOverlap K) :=
    Module.compHom _ (g.app (targetOverlap K)).hom
  have hlin : pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T
      (targetOverlap K)
      (g.app (targetOverlap K) ((overlapY K)^n) •
        sX.kaehler.presheaf.map
          (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op s) =
      (overlapY K)^n • pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T
        (targetOverlap K)
        (sX.kaehler.presheaf.map
          (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op s) := by
    exact (pushforwardHomSectionMap g sX.kaehler (p1Struct K).kaehler T
      (targetOverlap K)).map_smul ((overlapY K)^n) _
  rw [hlin, ← pushforwardHomSectionMap_restrict, hp]
  exact targetOverlapResidue_pole_polynomial K p n hn

end VasiuICM.ProjectiveLine
#print axioms VasiuICM.ProjectiveLine.originalOverlap_pole_extraction

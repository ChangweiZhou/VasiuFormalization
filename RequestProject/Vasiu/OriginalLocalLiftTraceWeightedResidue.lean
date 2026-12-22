import RequestProject.Vasiu.OriginalWholeChartDifferentialTaylor
import RequestProject.Vasiu.IdentityDivisorChosenTracePole
import RequestProject.Vasiu.PolynomialJetCoefficientReadback
import RequestProject.Vasiu.WeightedJetTaylorDifferential
import RequestProject.Vasiu.ProjectiveParameterOrigin

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Local numerical residue identity for the SAME original divisor lift and
supplied global differential. This does not yet identify a global PP class. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine PolynomialJet
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
local instance : IsIntegral A.carrier := A.carrier_isIntegral_of_field_of_relativeDimensionOne
local instance : IsIntegral (P1Proj K) := p1_isIntegral K

theorem exists_identity_localLift_trace_weightedResidue
    (s : Spec (.of K)) (t : A.carrier.presheaf.stalk (A.one s)) (ht : t ≠ 0)
    (htmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t})
    (g : A.carrier ⟶ P1Proj K) [IsFinite g] [Surjective g]
    (hbase : g ≫ p1Struct K = A.hom) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    A.carrier.fromSpecStalk (A.one s) ≫ g =
      genericParameterMap K (A.carrier.presheaf.stalk (A.one s)) t →
    letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
      (dominantFunctionFieldMap g).hom.toAlgebra
    ∀ hsep : Algebra.IsSeparable (P1Proj K).functionField A.carrier.functionField,
    let T := parameterMapDifferentialSheafTrace K A.hom g hbase hsep
    let W := g ⁻¹ᵁ U₀ K
    let O := g ⁻¹ᵁ targetOverlap K
    let hW : IsAffineOpen W :=
      (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
    let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
    let htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
      mem_nonZeroDivisors_iff_ne_zero.mpr ht
    letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
    letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
      Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
    ∃ (σ : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K)
      (hI : RingHom.ker σ.toRingHom = Ideal.span {t}),
      ∀ n : ℕ, 0 < n → ∃ (hx : A.one s ∈ W) (hb : b ∈ A.one.ker.ideal ⟨W,hW⟩),
        letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
          (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
        ∀ (ω : Γ(A.hom.kaehler,⊤)) (a : Γ(A.identityDivisorModule n,W)),
          ∃ f : Γ(A.carrier,O),
            (A.identityDivisorModule n).presheaf.map
              (homOfLE (g.preimage_mono (show targetOverlap K ≤ U₀ K from inf_le_left))).op a =
              f • Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) O (1 : Γ(A.carrier,O)) ∧
            targetOverlapResidue K
              (pushforwardHomSectionMap g A.hom.kaehler (p1Struct K).kaehler T (targetOverlap K)
                (f • A.hom.kaehler.presheaf.map (homOfLE (show O ≤ ⊤ from le_top)).op ω)) =
              principalAugmentationWeightedJetResidue σ htreg hI (n-1)
                (principalAugmentationTaylorDifferential σ htreg hI
                  (originalGlobalStalkDifferential A.hom ω W hW (A.one s) hx))
                (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom)^(n-1+1))
                  (A.carrier.presheaf.germ W (A.one s) hx
                    (A.identityDivisorNumerator n ⟨W,hW⟩ b hb a))) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  intro halign
  letI : Algebra (P1Proj K).functionField A.carrier.functionField :=
    (dominantFunctionFieldMap g).hom.toAlgebra
  intro hsep
  dsimp only
  let W := g ⁻¹ᵁ U₀ K
  let O := g ⁻¹ᵁ targetOverlap K
  let hW : IsAffineOpen W :=
    (Proj.isAffineOpen_basicOpen (P1Grading K) (Xc 0) (Xc_mem 0) one_pos).preimage g
  let b := chartPolynomialScalar K g 0 1 zero_ne_one_fin2 Polynomial.X
  have htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ht
  letI := (p1Struct K).sectionsAlgebra (targetOverlap K)
  letI : Module K Γ((p1Struct K).kaehler,targetOverlap K) :=
    Module.compHom _ (algebraMap K Γ(P1Proj K,targetOverlap K))
  have hnu : ¬ IsUnit t := by
    apply (IsLocalRing.mem_maximalIdeal _).mp
    rw [htmax]
    exact Ideal.subset_span (Set.mem_singleton t)
  have horigin := RationalExtension.image_eq_origin_of_stalk_alignment K (A.one s) t hnu g halign
  obtain ⟨σ,hI,hTaylor⟩ := A.exists_wholeChart_originalDifferential_taylor s t ht htmax g hbase halign
  refine ⟨σ,hI,?_⟩
  intro n hn
  obtain ⟨hx,hb,hjet⟩ := hTaylor n hn
  letI : Algebra (A.carrier.presheaf.stalk (A.one s)) (PowerSeries K) :=
    (principalAugmentationTaylor σ htreg hI).toRingHom.toAlgebra
  refine ⟨hx,hb,?_⟩
  intro ω a
  obtain ⟨f,hf,hres⟩ := A.identityDivisor_chosenTrace_overlap_pole g hbase s horigin n hn ω
    (actualWholeChartBasis K g 0 1 zero_ne_one_fin2) hsep hb a
  have hcoeff := polynomial_coeff_eq_of_jet_eq K n (n-1) (Nat.sub_lt hn (by decide))
    _ _ (hjet a ω)
  have hw := weightedJetResidue_eq_taylorDifferential σ htreg hI (n-1)
    (A.carrier.presheaf.germ W (A.one s) hx (A.identityDivisorNumerator n ⟨W,hW⟩ b hb a))
    (originalGlobalStalkDifferential A.hom ω W hW (A.one s) hx)
  exact ⟨f,hf,hres.trans (hcoeff.trans hw.symm)⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identity_localLift_trace_weightedResidue

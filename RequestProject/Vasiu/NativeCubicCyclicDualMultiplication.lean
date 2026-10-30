import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Vasiu.NativeCubicCyclicMultiplicationInvariant
import RequestProject.Verified.FpqcMorphismDescentGeneral

/-! The actual multiplication-by-n map descends uniquely along the produced
cyclic quotient. Both composite identities are proved for the same maps;
no dual morphism, factorization or target geometry is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

local instance nativeCyclicDualFinite :
    IsFinite (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).1
local instance nativeCyclicDualEtale :
    Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.1
local instance nativeCyclicDualSurjective :
    Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2
local instance nativeCyclicDualGraphIso :
    IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
  nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb

theorem existsUnique_nativeCyclicDual :
    ∃! d : nativeCyclicGluedQuotient W n hu P Q hn hb ⟶ projectiveScheme W,
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫ d =
        (projectiveCommGroupScheme W).mulByN n := by
  apply FpqcDescent.descendsMorphismsAlong_of_isAffineHom_of_general_target
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    ((projectiveCommGroupScheme W).mulByN n)
  apply (cancel_epi (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb))).mp
  apply Sigma.hom_ext
  intro c
  simp only [← Category.assoc,Sigma.ι_desc,nativeCyclicGluedQuotientGraph_fst,
    nativeCyclicGluedQuotientGraph_snd,Category.id_comp]
  exact (nativeCyclicTranslation_mulByN W n P Q hn hb c).symm

def nativeCyclicDual : nativeCyclicGluedQuotient W n hu P Q hn hb ⟶ projectiveScheme W :=
  (existsUnique_nativeCyclicDual W n hu P Q hn hb).choose

@[reassoc] theorem nativeCyclicQuotientProjection_dual :
    nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
      nativeCyclicDual W n hu P Q hn hb = (projectiveCommGroupScheme W).mulByN n :=
  (existsUnique_nativeCyclicDual W n hu P Q hn hb).choose_spec.1

@[reassoc] theorem nativeCyclicDual_over :
    nativeCyclicDual W n hu P Q hn hb ≫ structureMorphism W =
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb := by
  letI : Epi (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
    Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)).mp
  rw [← Category.assoc,nativeCyclicQuotientProjection_dual,
    nativeCyclicGluedQuotientProjection_over]
  exact (projectiveCommGroupScheme W).mulByN_comp_hom n

@[reassoc] theorem nativeCyclicDual_projection :
    nativeCyclicDual W n hu P Q hn hb ≫
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
        (nativeCyclicQuotientCommGroup W n hu P Q hn hb).mulByN n := by
  letI : Epi (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
    Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)).mp
  rw [← Category.assoc,nativeCyclicQuotientProjection_dual]
  exact nativeCyclicQuotientProjection_mulByN W n hu P Q hn hb n

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.existsUnique_nativeCyclicDual
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientProjection_dual
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicDual_over
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicDual_projection

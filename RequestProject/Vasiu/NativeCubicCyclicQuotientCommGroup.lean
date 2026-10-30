import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientGraphIso
import RequestProject.Vasiu.NativeCubicCyclicInverseSectionHom
import RequestProject.Vasiu.NativeCyclicQuotientGroupHom

/-! Actual native group structure on the produced global cyclic quotient of
an original elliptic cubic. The global quotient, finite étale surjectivity,
inverse-labelled kernel graph isomorphism and invariance are all produced
from the original unit-n full basis. No target group, quotient package,
homomorphism, degree or ellipticity premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

local instance nativeCyclicProducedFinite :
    IsFinite (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).1
local instance nativeCyclicProducedEtale :
    Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.1
local instance nativeCyclicProducedSurjective :
    Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  (nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb).2.2
local instance nativeCyclicProducedGraphIso :
    IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
  nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb

@[reassoc] theorem nativeCyclicGluedQuotientGraph_snd_sectionHom
    (c : Multiplicative (ZMod n)) :
    nativeCyclicGluedQuotientGraph W n hu P Q hn hb c ≫ pullback.snd _ _ =
      (projectiveCommGroupScheme W).quotientLabelTranslation
        (nativeCyclicInverseSectionHom W n P Q hn hb) c := by
  rw [nativeCyclicGluedQuotientGraph_snd,nativeCyclicInverseSectionHom_translation]

def nativeCyclicQuotientCommGroup : CommGroupSchemeOver (Spec (.of R)) :=
  (projectiveCommGroupScheme W).descendedQuotientCommGroup
    (nativeCyclicInverseSectionHom W n P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection_over W n hu P Q hn hb)
    (nativeCyclicInverseSectionHom_quotient_invariant W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_snd_sectionHom W n hu P Q hn hb)

@[simp] theorem nativeCyclicQuotientCommGroup_carrier :
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).carrier =
      nativeCyclicGluedQuotient W n hu P Q hn hb := rfl
@[simp] theorem nativeCyclicQuotientCommGroup_hom :
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).hom =
      nativeCyclicGluedQuotientStructure W n hu P Q hn hb := rfl
@[simp] theorem nativeCyclicQuotientCommGroup_one :
    (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one =
      (projectiveCommGroupScheme W).one ≫
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb := rfl

def nativeCyclicQuotientGroupHom : Grp.mk (projectiveCommGroupScheme W).overObj ⟶
    Grp.mk (nativeCyclicQuotientCommGroup W n hu P Q hn hb).overObj :=
  (projectiveCommGroupScheme W).descendedQuotientGroupHom
    (nativeCyclicInverseSectionHom W n P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection_over W n hu P Q hn hb)
    (nativeCyclicInverseSectionHom_quotient_invariant W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_snd_sectionHom W n hu P Q hn hb)

@[simp] theorem nativeCyclicQuotientGroupHom_left :
    (nativeCyclicQuotientGroupHom W n hu P Q hn hb).hom.hom.left =
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb := rfl

theorem nativeCyclicQuotientProjection_mulByN (k : ℕ) :
    (projectiveCommGroupScheme W).mulByN k ≫
        nativeCyclicGluedQuotientProjection W n hu P Q hn hb =
      nativeCyclicGluedQuotientProjection W n hu P Q hn hb ≫
        (nativeCyclicQuotientCommGroup W n hu P Q hn hb).mulByN k :=
  (projectiveCommGroupScheme W).descendedQuotient_mulByN
    (nativeCyclicInverseSectionHom W n P Q hn hb)
    (nativeCyclicGluedQuotientStructure W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientProjection_over W n hu P Q hn hb)
    (nativeCyclicInverseSectionHom_quotient_invariant W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_snd_sectionHom W n hu P Q hn hb) k

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientCommGroup
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientGroupHom_left
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientProjection_mulByN

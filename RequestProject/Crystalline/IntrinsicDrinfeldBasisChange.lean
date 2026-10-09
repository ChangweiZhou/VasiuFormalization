import RequestProject.Crystalline.IntrinsicDrinfeldBasisCoordinates
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Changing coordinates between genuine geometric Drinfeld bases

Two actual divisor bases determine an invertible modular coefficient map.
Its evaluation identity refers to the original represented section group.
This is the comparison needed to lift a prescribed lower-level basis.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R K : Type u} [CommRing R] [Field K]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] [Etale (G.torsion n).hom]

/-- The actual index homomorphism, with its literal n-torsion codomain. -/
def drinfeldIndexTorsionHom (P Q : SchemeHomOver t G.hom)
    (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
    Multiplicative (ZMod n × ZMod n) →*
      (powMonoidHom n : (Over.mk t ⟶ G.overObj) →* (Over.mk t ⟶ G.overObj)).ker :=
  (G.drinfeldIndexHom t P Q hP hQ).codRestrict _ (by
    intro z
    change (G.drinfeldIndexHom t P Q hP hQ z) ^ n = 1
    have hz : z ^ n = 1 := by
      change n • z.toAdd = (0 : ZMod n × ZMod n)
      ext <;> simp [nsmul_eq_mul]
    rw [← map_pow, hz, map_one])

/-- A genuine geometric basis is exactly a coordinate isomorphism on the
n-torsion of the original represented section group. -/
def IsDrinfeldBasisOver.indexTorsionEquiv
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) (hn : 2 ≤ n) :
    Multiplicative (ZMod n × ZMod n) ≃*
      (powMonoidHom n : (Over.mk t ⟶ G.overObj) →* (Over.mk t ⟶ G.overObj)).ker := by
  let hP := (h.generators_pow_eq_one G t hn).1
  let hQ := (h.generators_pow_eq_one G t hn).2
  apply MulEquiv.ofBijective (G.drinfeldIndexTorsionHom t P Q hP hQ)
  constructor
  · intro z w hzw
    exact h.drinfeldIndexHom_injective G t hP hQ (congrArg Subtype.val hzw)
  · intro q
    obtain ⟨z, hz⟩ := h.exists_drinfeldIndexHom G t hP hQ q.1 q.2
    exact ⟨Multiplicative.ofAdd z, Subtype.ext hz⟩

/-- Coordinates of a second genuine basis, expressed in the first one. -/
def drinfeldBasisChangeAddEquiv
    {P₁ Q₁ P₂ Q₂ : SchemeHomOver t G.hom}
    (h₁ : G.IsDrinfeldBasisOver n t P₁ Q₁)
    (h₂ : G.IsDrinfeldBasisOver n t P₂ Q₂) (hn : 2 ≤ n) :
    ZMod n × ZMod n ≃+ ZMod n × ZMod n :=
  (h₂.indexTorsionEquiv G t hn |>.trans (h₁.indexTorsionEquiv G t hn).symm).toAdditive

/-- Additivity supplies the modular linearity; no separate scalar hypothesis
is imposed on the original represented group. -/
def drinfeldBasisChangeLinearEquiv
    {P₁ Q₁ P₂ Q₂ : SchemeHomOver t G.hom}
    (h₁ : G.IsDrinfeldBasisOver n t P₁ Q₁)
    (h₂ : G.IsDrinfeldBasisOver n t P₂ Q₂) (hn : 2 ≤ n) :
    (ZMod n × ZMod n) ≃ₗ[ZMod n] (ZMod n × ZMod n) :=
  LinearEquiv.ofBijective
    ((G.drinfeldBasisChangeAddEquiv t h₁ h₂ hn).toAddMonoidHom.toZModLinearMap n)
    (G.drinfeldBasisChangeAddEquiv t h₁ h₂ hn).bijective

theorem drinfeldBasisChange_evaluation
    {P₁ Q₁ P₂ Q₂ : SchemeHomOver t G.hom}
    (h₁ : G.IsDrinfeldBasisOver n t P₁ Q₁)
    (h₂ : G.IsDrinfeldBasisOver n t P₂ Q₂) (hn : 2 ≤ n)
    (z : ZMod n × ZMod n) :
    G.drinfeldIndexHom t P₁ Q₁
      (h₁.generators_pow_eq_one G t hn).1 (h₁.generators_pow_eq_one G t hn).2
      (Multiplicative.ofAdd (G.drinfeldBasisChangeLinearEquiv t h₁ h₂ hn z)) =
    G.drinfeldIndexHom t P₂ Q₂
      (h₂.generators_pow_eq_one G t hn).1 (h₂.generators_pow_eq_one G t hn).2
      (Multiplicative.ofAdd z) := by
  exact congrArg Subtype.val
    ((h₁.indexTorsionEquiv G t hn).apply_symm_apply
      (h₂.indexTorsionEquiv G t hn (Multiplicative.ofAdd z)))

end VasiuICM.CommGroupSchemeOver

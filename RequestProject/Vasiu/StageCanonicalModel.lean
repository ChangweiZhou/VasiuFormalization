import RequestProject.Vasiu.StageRationalModelProperties
import RequestProject.Vasiu.StageHeckeGeneralPoints

set_option maxHeartbeats 1000000

/-!
# The finite-level moduli schemes form a canonical model, given reciprocity

For the levels `K(N)` with `3 ∣ N` and `N` prime to `p`, the rational moduli schemes of elliptic
curves with full level `N`, with their complex uniformizations, satisfy every condition of
`CanonicalShimuraModel.IsCanonicalModel` except reciprocity at CM points:
`stage_isCanonicalModel_of_reciprocity` takes exactly that as its hypothesis.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.CanonicalShimuraModel
open ModularCurveShimura

variable {K K' : Subgroup FiniteAdelicGL2} {X : RationalScheme}

/-- Transport of a complex uniformization along an equality of levels. -/
def ComplexUniformization.ofEq (h : K = K') (U : ComplexUniformization K X) :
    ComplexUniformization K' X := h ▸ U

theorem ComplexUniformization.ofEq_shimuraPoint (h : K = K') (U : ComplexUniformization K X)
    (J : HodgeDomain) (a : FiniteAdelicGL2) :
    (U.ofEq h).equiv (shimuraPoint K' J a) = U.equiv (shimuraPoint K J a) := by
  subst h; rfl

theorem ComplexUniformization.isHolomorphic_ofEq (h : K = K') (U : ComplexUniformization K X) :
    IsHolomorphicUniformization (U.ofEq h) ↔ IsHolomorphicUniformization U := by
  subst h; rfl

theorem ComplexUniformization.satisfiesReciprocity_ofEq (h : K = K')
    (U : ComplexUniformization K X) :
    SatisfiesReciprocity (U.ofEq h) ↔ SatisfiesReciprocity U := by
  subst h; rfl

theorem spec_to_rat_ext {A : CommRingCat} (f g : Spec A ⟶ Spec (CommRingCat.of ℚ)) : f = g := by
  obtain ⟨f', rfl⟩ := Spec.map_surjective f
  obtain ⟨g', rfl⟩ := Spec.map_surjective g
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext_rat _ _

end VasiuICM.CanonicalShimuraModel

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction CanonicalShimuraModel

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (hp5 : 5 ≤ p)

/-- The principal levels `K(N)`, `3 ∣ N`, `N` prime to `p`. -/
def stageLevels : Set (Subgroup FiniteAdelicGL2) :=
  Set.range fun i : AwayRationalDrinfeldIndex p => generalLinearTwoFiniteAdelePrincipalLevel i.val

/-- A level index of a level in `stageLevels`. -/
def stageLevelIndex (K : stageLevels p) : AwayRationalDrinfeldIndex p := Classical.choose K.2

theorem stageLevelIndex_spec (K : stageLevels p) :
    generalLinearTwoFiniteAdelePrincipalLevel (stageLevelIndex p K).val = K.1 :=
  Classical.choose_spec K.2

/-- The rational model at a level of `stageLevels`. -/
def stageModel (K : stageLevels p) : RationalScheme := stageRationalScheme p (stageLevelIndex p K)

/-- Its complex uniformization. -/
def stageModelUniformization (K : stageLevels p) :
    ComplexUniformization K.1 (stageModel p K) :=
  (stageUniformization p hp h3p (stageLevelIndex p K)).ofEq (stageLevelIndex_spec p K)

theorem stageModelUniformization_shimuraPoint (K : stageLevels p) (J : HodgeDomain)
    (a : FiniteAdelicGL2) :
    ((stageModelUniformization p hp h3p K).equiv (shimuraPoint K.1 J a)).1 =
      fullAdelicOriginalStagePoint p hp h3p (stageLevelIndex p K) J
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ a) := by
  unfold stageModelUniformization
  rw [ComplexUniformization.ofEq_shimuraPoint]
  rfl

include hp5 in
/-- **Every condition of the canonical model except reciprocity holds**: smooth, separated,
quasi-compact, holomorphic uniformization and Hecke maps for every `g ∈ GL₂(𝔸_f)`. -/
theorem stage_isCanonicalModel_of_reciprocity
    (hrec : ∀ i : AwayRationalDrinfeldIndex p,
      SatisfiesReciprocity (stageUniformization p hp h3p i)) :
    IsCanonicalModel (stageLevels p) (stageModel p) (stageModelUniformization p hp h3p) where
  smooth K := stageRationalScheme_smooth p _
  separated K := stageRationalScheme_separated p _
  quasiCompact K := stageRationalScheme_quasiCompact p _
  holomorphic K :=
    (ComplexUniformization.isHolomorphic_ofEq _ _).mpr (stageUniformization_isHolomorphic p hp h3p _)
  reciprocity K := (ComplexUniformization.satisfiesReciprocity_ofEq _ _).mpr (hrec _)
  hecke K K' g hg := by
    let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (A := FiniteAdeles)
    have hK := stageLevelIndex_spec p K
    have hK' := stageLevelIndex_spec p K'
    have hG : ∀ k ∈ generalLinearTwoMatrixPrincipalLevel (stageLevelIndex p K).val,
        (e g)⁻¹ * k * e g ∈ generalLinearTwoMatrixPrincipalLevel (stageLevelIndex p K').val := by
      intro k hk
      have hk' : e.symm k ∈ K.1 := by
        rw [← hK, generalLinearTwoFiniteAdelePrincipalLevel, Subgroup.mem_comap]
        simpa [e] using hk
      have h2 := hg _ hk'
      rw [← hK', generalLinearTwoFiniteAdelePrincipalLevel, Subgroup.mem_comap] at h2
      simpa [e, map_mul, map_inv] using h2
    obtain ⟨T, hT⟩ := exists_stageHecke p hp h3p hp5 _ _ (e g) hG
    refine ⟨T, spec_to_rat_ext _ _, fun J a => ?_⟩
    rw [stageModelUniformization_shimuraPoint, stageModelUniformization_shimuraPoint, map_mul]
    exact hT J (e a)

end VasiuICM.StandardModularPeriodUniformization

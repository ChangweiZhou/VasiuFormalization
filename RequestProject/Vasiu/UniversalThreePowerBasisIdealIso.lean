import RequestProject.Vasiu.UniversalThreePowerBasisIdeal
import RequestProject.Vasiu.UniversalBasisAffineSchemeClassifier

/-! The SAME chosen higher-basis algebra is isomorphic to the actual native
basis cut. Both inverse maps are determined by the original two sections. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def threePowerBasisAlgebraToIdeal (r : ℕ) :
    Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) ⟶
      (threePowerBasisIdeal R r).subscheme :=
  Classical.choose (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot
    (threePowerBasisIdeal R r) (threePowerBasisPairMap R r)
    (threePowerBasisIdeal_pairMap_comap R r))

@[reassoc] theorem threePowerBasisAlgebraToIdeal_fac (r : ℕ) :
    threePowerBasisAlgebraToIdeal R r ≫ (threePowerBasisIdeal R r).subschemeι =
      threePowerBasisPairMap R r :=
  Classical.choose_spec (AnthropicBasisRepresentationAux.exists_fac_of_comap_eq_bot
    (threePowerBasisIdeal R r) (threePowerBasisPairMap R r)
    (threePowerBasisIdeal_pairMap_comap R r))

@[reassoc] theorem threePowerBasisAlgebraToIdeal_over (r : ℕ) :
    threePowerBasisAlgebraToIdeal R r ≫ threePowerBasisIdealBase R r =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (threePowerBasisAlgebra R r).carrier)) := by
  rw [threePowerBasisIdealBase,← Category.assoc,threePowerBasisAlgebraToIdeal_fac,
    threePowerBasisPairMap_over]

@[reassoc] theorem threePowerBasisAlgebraToIdeal_first (r : ℕ) :
    threePowerBasisAlgebraToIdeal R r ≫ (threePowerBasisIdealFirst R r).val =
      (threePowerBasisAlgebra R r).first.val := by
  change threePowerBasisAlgebraToIdeal R r ≫ (threePowerBasisIdeal R r).subschemeι ≫ _ = _
  rw [← Category.assoc,threePowerBasisAlgebraToIdeal_fac,threePowerBasisPairMap_first]

@[reassoc] theorem threePowerBasisAlgebraToIdeal_second (r : ℕ) :
    threePowerBasisAlgebraToIdeal R r ≫ (threePowerBasisIdealSecond R r).val =
      (threePowerBasisAlgebra R r).second.val := by
  change threePowerBasisAlgebraToIdeal R r ≫ (threePowerBasisIdeal R r).subschemeι ≫ _ = _
  rw [← Category.assoc,threePowerBasisAlgebraToIdeal_fac,threePowerBasisPairMap_second]

local instance (r : ℕ) : IsFinite (threePowerBasisIdealBase R r) :=
  (threePowerBasisIdeal_finiteEtale R r).1
local instance (r : ℕ) : IsAffine (threePowerBasisIdeal R r).subscheme :=
  isAffine_of_isAffineHom (threePowerBasisIdealBase R r)

def threePowerBasisIdealToAlgebra (r : ℕ) :
    (threePowerBasisIdeal R r).subscheme ⟶
      Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) :=
  (threePowerBasisAlgebra R r).affineSchemeClassify (threePowerBasisIdealBase R r)
    (threePowerBasisIdealFirst R r) (threePowerBasisIdealSecond R r)
    (threePowerBasisIdeal_basis R r)

theorem threePowerBasisIdealToAlgebra_spec (r : ℕ) :
    threePowerBasisIdealToAlgebra R r ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (CoordinateRing R) (threePowerBasisAlgebra R r).carrier)) =
        threePowerBasisIdealBase R r ∧
    threePowerBasisIdealToAlgebra R r ≫ (threePowerBasisAlgebra R r).first.val =
      (threePowerBasisIdealFirst R r).val ∧
    threePowerBasisIdealToAlgebra R r ≫ (threePowerBasisAlgebra R r).second.val =
      (threePowerBasisIdealSecond R r).val :=
  (threePowerBasisAlgebra R r).affineSchemeClassify_spec _ _ _ _

theorem threePowerBasisAlgebraToIdeal_inv (r : ℕ) :
    threePowerBasisAlgebraToIdeal R r ≫ threePowerBasisIdealToAlgebra R r = 𝟙 _ := by
  let C := threePowerBasisAlgebra R r
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C.carrier))
  have hc := C.affineSchemeClassify_unique t C.first C.second C.basis
    (threePowerBasisAlgebraToIdeal R r ≫ threePowerBasisIdealToAlgebra R r) (by
      refine ⟨?_,?_,?_⟩
      · rw [Category.assoc,(threePowerBasisIdealToAlgebra_spec R r).1,
          threePowerBasisAlgebraToIdeal_over]
      · rw [Category.assoc,(threePowerBasisIdealToAlgebra_spec R r).2.1,
          threePowerBasisAlgebraToIdeal_first]
      · rw [Category.assoc,(threePowerBasisIdealToAlgebra_spec R r).2.2,
          threePowerBasisAlgebraToIdeal_second])
  have hi := C.affineSchemeClassify_unique t C.first C.second C.basis (𝟙 _)
    (by simp [t])
  exact hc.trans hi.symm

theorem threePowerBasisIdealToAlgebra_inv (r : ℕ) :
    threePowerBasisIdealToAlgebra R r ≫ threePowerBasisAlgebraToIdeal R r = 𝟙 _ := by
  apply (cancel_mono (threePowerBasisIdeal R r).subschemeι).mp
  rw [Category.assoc,threePowerBasisAlgebraToIdeal_fac,Category.id_comp]
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  have hw := G.basisTorsionPairMap_unique (threePowerBasisIdealBase R r)
    (threePowerLevel_two_le r) (threePowerBasisIdealFirst R r)
    (threePowerBasisIdealSecond R r) (threePowerBasisIdeal_basis R r)
    (threePowerBasisIdealToAlgebra R r ≫ threePowerBasisPairMap R r) (by
      rw [Category.assoc,threePowerBasisPairMap_first]
      exact (threePowerBasisIdealToAlgebra_spec R r).2.1) (by
      rw [Category.assoc,threePowerBasisPairMap_second]
      exact (threePowerBasisIdealToAlgebra_spec R r).2.2)
  have hi := G.basisTorsionPairMap_unique (threePowerBasisIdealBase R r)
    (threePowerLevel_two_le r) (threePowerBasisIdealFirst R r)
    (threePowerBasisIdealSecond R r) (threePowerBasisIdeal_basis R r)
    (threePowerBasisIdeal R r).subschemeι rfl rfl
  exact hw.trans hi.symm

def threePowerBasisAlgebraIsoIdeal (r : ℕ) :
    Spec (CommRingCat.of (threePowerBasisAlgebra R r).carrier) ≅
      (threePowerBasisIdeal R r).subscheme where
  hom := threePowerBasisAlgebraToIdeal R r
  inv := threePowerBasisIdealToAlgebra R r
  hom_inv_id := threePowerBasisAlgebraToIdeal_inv R r
  inv_hom_id := threePowerBasisIdealToAlgebra_inv R r

@[reassoc] theorem threePowerBasisAlgebraIsoIdeal_over (r : ℕ) :
    (threePowerBasisAlgebraIsoIdeal R r).hom ≫ threePowerBasisIdealBase R r =
      Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
        (threePowerBasisAlgebra R r).carrier)) :=
  threePowerBasisAlgebraToIdeal_over R r

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisAlgebraIsoIdeal
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisAlgebraIsoIdeal_over

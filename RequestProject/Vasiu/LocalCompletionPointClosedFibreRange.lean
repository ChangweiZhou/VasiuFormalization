import RequestProject.Vasiu.LocalCompletionPointPowerZero
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Fiber

/-! The literal zeroth residue quotient at the localized completion gives
an embedded fibre with precisely the range of the native closed fibre. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]

theorem localCompletionPointPowerZeroMap_ker :
    RingHom.ker (localCompletionPointPowerZeroMap B) =
      IsLocalRing.maximalIdeal (LocalCompletionPointRing B) := by
  ext x
  change (localCompletionPowerZeroResidueEquiv B).symm
      (localCompletionPointResidueMap B x) = 0 ↔ _
  rw [RingEquiv.map_eq_zero_iff]
  rw [← RingHom.mem_ker,localCompletionPointResidueMap_ker]

instance localCompletionPointPowerZeroSpecMap_isClosedImmersion :
    IsClosedImmersion (localCompletionPointPowerZeroSpecMap B) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (localCompletionPointPowerZeroMap B))
    (localCompletionPointPowerZeroMap_surjective B)

theorem localCompletionPointPowerZeroSpecMap_range :
    Set.range (localCompletionPointPowerZeroSpecMap B) =
      {IsLocalRing.closedPoint (LocalCompletionPointRing B)} := by
  change Set.range (PrimeSpectrum.comap (localCompletionPointPowerZeroMap B)) = _
  rw [range_comap_of_surjective _ _
    (localCompletionPointPowerZeroMap_surjective B),localCompletionPointPowerZeroMap_ker]
  ext x
  rw [PrimeSpectrum.mem_zeroLocus,Set.mem_singleton_iff]
  change IsLocalRing.maximalIdeal (LocalCompletionPointRing B) ≤ x.asIdeal ↔ _
  constructor
  · intro hx
    apply PrimeSpectrum.ext
    exact ((IsLocalRing.maximalIdeal.isMaximal (LocalCompletionPointRing B)).eq_of_le
      x.isPrime.ne_top hx).symm
  · intro hx
    subst x
    exact le_rfl

theorem localCompletionPointPowerZero_fibre_range {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (LocalCompletionPointRing B))) :
    Set.range (pullback.fst p (localCompletionPointPowerZeroSpecMap B)) =
      Set.range (p.fiberι (IsLocalRing.closedPoint (LocalCompletionPointRing B))) := by
  rw [Scheme.Pullback.range_fst,localCompletionPointPowerZeroSpecMap_range,
    Scheme.Hom.range_fiberι]

end VasiuICM
#print axioms VasiuICM.localCompletionPointPowerZeroMap_ker
#print axioms VasiuICM.localCompletionPointPowerZeroSpecMap_range
#print axioms VasiuICM.localCompletionPointPowerZero_fibre_range

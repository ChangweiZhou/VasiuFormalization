import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Vasiu.SmoothSchemeReduced
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Connectedness and reducedness of the original abelian scheme over a field

The stored geometric-connectedness hypothesis applies after base change to
the algebraic closure of the base field. The projection to the original
carrier is surjective, so connectedness descends along this continuous map.
Smoothness over the integral field spectrum also gives reducedness of the
original carrier. No source-integrality or global-section hypothesis is added.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace VasiuICM

/-- Geometric connectedness over a field implies connectedness of the
original scheme, by descent from its algebraic-closure base change. -/
theorem HasGeometricallyConnectedFibres.connectedSpace_of_field
    {K : Type u} [Field K] {X : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of K)}
    (hf : HasGeometricallyConnectedFibres f) : ConnectedSpace X := by
  let s : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
  letI : Surjective s := ⟨Function.surjective_to_subsingleton s⟩
  letI : ConnectedSpace ((pullback f s : Scheme.{u}) : Type u) :=
    hf (AlgebraicClosure K) s
  exact (pullback.fst f s).surjective.connectedSpace (pullback.fst f s).continuous

namespace AbelianSchemeCore

/-- The actual carrier of an abelian scheme over a field is connected. -/
theorem carrier_connectedSpace_of_field
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    ConnectedSpace A.carrier :=
  A.connected_fibres.connectedSpace_of_field

/-- The actual carrier of an abelian scheme over a field is reduced. -/
theorem carrier_isReduced_of_field
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K))) :
    AlgebraicGeometry.IsReduced A.carrier :=
  smoothScheme_isReduced_of_integral_base A.hom

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.HasGeometricallyConnectedFibres.connectedSpace_of_field
#print axioms VasiuICM.AbelianSchemeCore.carrier_connectedSpace_of_field
#print axioms VasiuICM.AbelianSchemeCore.carrier_isReduced_of_field

import RequestProject.Vasiu.SmoothCurveStalkDomain
import RequestProject.Vasiu.ConnectedDomainStalks
import RequestProject.Vasiu.AbelianSchemeFieldConnected

/-! Original abelian curve integrality from actual smooth stalk domains and
the original stored geometric connectedness. No extra integral premise. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem carrier_isIntegral_of_field_of_relativeDimensionOne
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    [SmoothOfRelativeDimension 1 A.hom] : IsIntegral A.carrier := by
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : ConnectedSpace A.carrier := A.carrier_connectedSpace_of_field
  letI : IsReduced A.carrier := A.carrier_isReduced_of_field
  have hdom : ∀ x : A.carrier, IsDomain (A.carrier.presheaf.stalk x) := by
    intro x
    exact (RationalExtension.domain_valuationRing_stalk_of_smoothCurve K A.hom x).choose
  letI : IrreducibleSpace A.carrier :=
    VasiuICM.irreducibleSpace_of_connected_of_stalk_isDomain A.carrier hdom
  exact isIntegral_of_irreducibleSpace_of_isReduced A.carrier

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.carrier_isIntegral_of_field_of_relativeDimensionOne

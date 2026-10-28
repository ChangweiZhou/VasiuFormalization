import RequestProject.Vasiu.NoetherianIrreducibleClosedCover
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! The actual subscheme cut out by the vanishing ideal of a closed set is
reduced. No reducedness assumption on its ambient scheme is needed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

 theorem vanishingIdeal_subscheme_isReduced (X : Scheme.{u}) (Z : Closeds X) :
    IsReduced (Scheme.IdealSheafData.vanishingIdeal Z).subscheme := by
  let I := Scheme.IdealSheafData.vanishingIdeal Z
  letI (U : X.affineOpens) : _root_.IsReduced (Γ(X,U) ⧸ I.ideal U) := by
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    change (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' Z)).IsRadical
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  letI : ∀ U : I.subschemeCover.openCover.I₀,
      IsReduced (I.subschemeCover.openCover.X U) := fun U => by
    let V : X.affineOpens := U
    change IsReduced (Spec (.of (Γ(X,V) ⧸ I.ideal V)))
    infer_instance
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

instance irreducibleClosedComponentScheme_isReduced
    (X : Scheme.{u}) (Z : IrreducibleClosedComponentIndex X) :
    IsReduced (irreducibleClosedComponentScheme X Z) :=
  vanishingIdeal_subscheme_isReduced X
    ⟨Z.1,isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩

end VasiuICM
#print axioms VasiuICM.vanishingIdeal_subscheme_isReduced
#print axioms VasiuICM.irreducibleClosedComponentScheme_isReduced

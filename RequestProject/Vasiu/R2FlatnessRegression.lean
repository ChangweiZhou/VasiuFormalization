import RequestProject.Conditional.AE3ContractedQuotientFlatness

/-!
# P2 contracted-quotient flatness regression

These fixtures expose the three current source-facing routes to flatness of an
actual contracted quotient.  They keep the geometric hypotheses explicit; no
route is treated as an instance for the corrected AE.3 source branch.
-/

namespace VasiuICM

universe u v

open PiContractedQuotientFlatness
open scoped TensorProduct

theorem contracted_quotient_flat_from_smooth
    (D : PiGenericFibreSubgroupData.{u, v})
    (hsmooth : Algebra.Smooth D.R D.closureQuotient) :
    Module.Flat D.R D.closureQuotient :=
  flat_of_smooth D hsmooth

theorem contracted_quotient_flat_from_dedekind_torsion_free
    (D : PiGenericFibreSubgroupData.{u, v}) [IsDedekindDomain D.R]
    (htors : Submodule.torsion D.R D.closureQuotient = ⊥) :
    Module.Flat D.R D.closureQuotient :=
  flat_of_torsion_eq_bot_of_isDedekindDomain D htors

theorem contracted_quotient_flat_from_finite_flat_cover
    (D : PiGenericFibreSubgroupData.{u, v})
    {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Type u)
    [∀ i, CommRing (S i)] [∀ i, Algebra D.R (S i)]
    [∀ i, Module.Flat D.R (S i)]
    (hcover : ∀ m : Ideal D.R, m.IsMaximal →
      ∃ i, Ideal.map (algebraMap D.R (S i)) m ≠ ⊤)
    (hflat : ∀ i, Module.Flat (S i) (S i ⊗[D.R] D.closureQuotient)) :
    Module.Flat D.R D.closureQuotient :=
  flat_of_flatCover D S hcover hflat

end VasiuICM

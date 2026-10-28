import RequestProject.Vasiu.IrreducibleChowModification
import RequestProject.Vasiu.SuppliedProperSurjectiveImmersedCoverEventuallyProper

/-! Genuine eventual properness for an irreducible separated finite-type
scheme over a noetherian coefficient ring. The proper-surjective immersed
cover is PRODUCED from the actual affine charts, not supplied as a premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [IsNoetherianRing D]
  [CommRing R] [Algebra D R] {X : Scheme.{u}} [IrreducibleSpace X]

theorem irreducible_scheme_eventually_proper
    (p : X ⟶ Spec (.of D)) [QuasiCompact p] [IsSeparated p] [LocallyOfFiniteType p]
    [IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D R))))]
    (E0 : Subalgebra D R) (hE0 : E0.FG) :
    ∃ E : Subalgebra D R, E0 ≤ E ∧ E.FG ∧
      IsProper (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap D E)))) := by
  letI : LocallyOfFinitePresentation p := by
    constructor
    intro V hV W hW hWV
    letI : IsNoetherianRing Γ(Spec (.of D),V) :=
      IsLocallyNoetherian.component_noetherian ⟨V,hV⟩
    exact RingHom.FinitePresentation.of_finiteType.mp (p.finiteType_appLE hV hW hWV)
  obtain ⟨Y,P,π,k,pP,hπ,hπsurj,hk,hkqc,hpP,hover,hqc,hsep,hfp⟩ :=
    irreducible_exists_chow_modification p
  letI : IsProper π := hπ
  letI : Surjective π := hπsurj
  letI : IsImmersion k := hk
  letI : IsProper pP := hpP
  letI : QuasiCompact (π ≫ p) := hqc
  letI : IsSeparated (π ≫ p) := hsep
  letI : LocallyOfFinitePresentation (π ≫ p) := hfp
  exact supplied_proper_surjective_immersed_cover_eventually_proper
    p (π ≫ p) pP π rfl k hover.symm E0 hE0

end VasiuICM
#print axioms VasiuICM.irreducible_scheme_eventually_proper

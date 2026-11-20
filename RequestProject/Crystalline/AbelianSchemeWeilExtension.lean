import RequestProject.Crystalline.AbelianSchemeCore
import RequestProject.Crystalline.AnthropicRelativeGroupLawBridge
import RequestProject.External.FLT.WeilExtension.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_extension_of_subset_opens
import RequestProject.External.FLT.WeilExtension.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_existsUnique_extension_hom_of_genericFibre
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Weil extension for the project's abelian schemes over a discrete valuation ring

Also: unique extension of generic-fibre homomorphisms (donor
`AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre`).

The donor theorem `AbelianSchemePropertyBundle.exists_extension_of_subset_opens`
(ported in `RequestProject/External/FLT/WeilExtension`) is applied to the project's
`AbelianSchemeCore` over `Spec O`.  The only input not already carried by
`AbelianSchemeCore` is the donor's *topological* connectedness of fibres, which is derived
here from the stored geometric connectedness by base change to an algebraic closure of the
residue field.  No new hypothesis is introduced.
-/

set_option autoImplicit false

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open NeronModelInfra GoodReductionJacobian

namespace VasiuICM.AbelianSchemeCore

variable {O : Type u} [CommRing O]

/-- Geometric connectedness of the fibres implies the donor's topological condition: every
set-theoretic fibre of the structure morphism is connected. -/
theorem isConnected_preimage_singleton (A : AbelianSchemeCore (Spec (CommRingCat.of O)))
    (s : Spec (CommRingCat.of O)) : _root_.IsConnected (A.hom.base ⁻¹' {s}) := by
  let k := (Spec (CommRingCat.of O)).residueField s
  let s' : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of O) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫
      (Spec (CommRingCat.of O)).fromSpecResidueField s
  haveI : ConnectedSpace ((pullback A.hom s' : Scheme.{u}) : Type u) :=
    A.connected_fibres (AlgebraicClosure k) s'
  have hpt : ∀ z, s'.base z = s := fun z => by
    simp only [s', Scheme.Hom.comp_base, TopCat.comp_app]
    exact Scheme.fromSpecResidueField_apply _ _
  have hrange : Set.range s'.base = {s} := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact hpt z
    · rintro rfl
      obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure k))) := inferInstance
      exact ⟨z, hpt z⟩
  have h := Scheme.Pullback.range_fst A.hom s'
  rw [hrange] at h
  rw [← h]
  exact isConnected_range (pullback.fst A.hom s').continuous

/-- The project's abelian scheme over `Spec O` satisfies the donor's abelian-scheme bundle,
with the group law of `AnthropicRelativeGroupLawBridge`. -/
theorem anthropicAbelianSchemePropertyBundle (A : AbelianSchemeCore (Spec (CommRingCat.of O))) :
    AbelianSchemePropertyBundle O A.hom where
  smooth := A.smooth_hom
  proper := A.isProper_hom
  connectedFibres := A.isConnected_preimage_singleton
  hasGroupLaw := ⟨A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw⟩

/-- **Weil extension for abelian schemes over a DVR.**  Let `T` be smooth over `Spec O`, `O` a
discrete valuation ring, and `V ⊆ T` open, containing the generic fibre and meeting every
irreducible component of the special fibre.  Every `O`-morphism `V ⟶ A` extends to an
`O`-morphism `T ⟶ A`. -/
theorem exists_extension_of_subset_opens [IsDomain O] [IsDiscreteValuationRing O]
    (A : AbelianSchemeCore (Spec (CommRingCat.of O))) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of O)) [Smooth t] (V : T.Opens)
    (hVη : ∀ x : T, t.base x ≠ IsLocalRing.closedPoint O → x ∈ V)
    (hVs : ∀ Z ∈ irreducibleComponents {x : T // t.base x = IsLocalRing.closedPoint O},
      ∃ x ∈ Z, x.1 ∈ V)
    (v : SchemeHomOver (V.ι ≫ t) A.hom) :
    ∃ φ : SchemeHomOver t A.hom, V.ι ≫ φ.1 = v.1 :=
  AbelianSchemePropertyBundle.exists_extension_of_subset_opens O
    A.anthropicAbelianSchemePropertyBundle t V hVη hVs v

/-- **Unique extension of generic-fibre homomorphisms into an abelian scheme over a DVR.**
For a smooth `O`-scheme `T` with a relative group law `LT`, every homomorphism of generic
fibres `T_K ⟶ A_K` (compatible with the generic-fibre group laws) is the generic fibre of a
unique `O`-morphism `T ⟶ A`, and that morphism is a homomorphism. -/
theorem existsUnique_extension_hom_of_genericFibre [IsDomain O] [IsDiscreteValuationRing O]
    (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K]
    (A : AbelianSchemeCore (Spec (CommRingCat.of O))) {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of O)} [Smooth t] (LT : RelativeGroupLaw O t)
    (φK : SchemeHomOver (RelativeGroupLaw.genericFibreStr K t)
      (RelativeGroupLaw.genericFibreStr K A.hom))
    (hφK : ∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of K))
        (x y : SchemeHomOver s (RelativeGroupLaw.genericFibreStr K t)),
        NeronModelInfra.schemeHomOverComp ((LT.genericFibre K).mul s x y) φK =
          ((A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw).genericFibre K).mul s
            (NeronModelInfra.schemeHomOverComp x φK) (NeronModelInfra.schemeHomOverComp y φK)) :
    ∃! φ : SchemeHomOver t A.hom,
      genericFibreRestrict O K A.hom t φ = φK ∧
      ∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of O)) (x y : SchemeHomOver s t),
        NeronModelInfra.schemeHomOverComp (LT.mul s x y) φ =
          A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.mul s
            (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ) :=
  AbelianSchemePropertyBundle.existsUnique_extension_hom_of_genericFibre O K
    A.anthropicAbelianSchemePropertyBundle A.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw
    LT φK hφK

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.isConnected_preimage_singleton
#print axioms VasiuICM.AbelianSchemeCore.exists_extension_of_subset_opens
#print axioms VasiuICM.AbelianSchemeCore.existsUnique_extension_hom_of_genericFibre

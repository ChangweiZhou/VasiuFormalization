import RequestProject.Vasiu.StandardModularFineLevelThreeGroupLaw
import RequestProject.Vasiu.StandardModularFineLevelThreeFibreSections
import RequestProject.Verified.ConstantFiniteGroupHopf
import RequestProject.Verified.HopfTransportBialgHom
import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# A transported finite Hopf group and its level-three basis

Scope: `E[3]` below is shorthand for the chosen, explicitly split torsion
algebra. This module transports a Hopf structure to that algebra and proves
fieldwise compatibility with elliptic-curve addition. It does not identify
this object with the independently constructed geometric kernel of `[3]` on
the universal elliptic scheme. That relative kernel comparison remains open.

`StandardModularFineLevelThreeGroupLaw` proves that the nine universal
three-torsion sections of the fine level-three family are closed under the
chord–tangent construction of the universal Weierstrass curve, over the base
ring `R = CoordinateRing` itself, and that the resulting addition makes the
index set `SecIdx` an abelian group.  `StandardModularFineLevelThreeGroupScheme`
proves that evaluation at those nine sections identifies the chosen torsion
algebra with the algebra of functions on the index set.

Combining the two, this module equips that algebra with an actual **finite group
scheme** structure over the fine level-three base: its comultiplication
transports the index group law along the proved splitting. It constructs

`levelBasisGroupHom : (ℤ/3ℤ)²_S ⟶ E[3]`,

an actual morphism of affine group schemes over `S`, induced by the two
universal sections `P = (0,0)` and `Q = (C, B+C)`, which is proved to be an
**isomorphism** of group schemes.

## Main declarations

* `threeTorsionGroupScheme`: the transported affine Hopf group over the fine
  level-three base, pending its intrinsic geometric kernel identification;
* `constantLevelGroupScheme'`: the constant group scheme `(ℤ/3ℤ)²_S`;
* `levelBasisGroupHom`: the morphism of group schemes induced by the two
  universal sections;
* `levelBasisGroupHom_isIso`: it is an isomorphism;
* `fibreSectionOf_addIdx`: fibrewise, the ring-level chord–tangent law is the
  addition of `WeierstrassCurve.Affine.Point`, so the morphism is fibrewise the
  group isomorphism onto the three-torsion;
* `addAffIdx_spec_baseChange_inr`, `addAffIdx_spec_baseChange_inl`: the group
  law of the nine sections is preserved by an arbitrary base change.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open ThreeTorsionSplitAlgebra ConstantGroupHopf TensorProduct

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

/-- The coordinate algebra of the constant group scheme with group `SecIdx`. -/
abbrev SecCoord : Type := ConstantGroupHopf.Coord CoordinateRing SecIdx

/-- The coordinate algebra of the constant group scheme `(ℤ/3ℤ)²_S`. -/
abbrev LevelCoord : Type := ConstantGroupHopf.Coord CoordinateRing (ZMod 3 × ZMod 3)

/-! ## Evaluation at the nine sections, indexed by the group `SecIdx` -/

-- Mathlib Dec 2026: `≃ₐ` now asks for bare `Add`/`Mul`/`SMul`; searching them on this product
-- ring directly times out, so they are read off its ring and algebra structure.
local instance : Add threeTorsionAlgebra := Distrib.toAdd
local instance : Mul threeTorsionAlgebra := Distrib.toMul
local instance : SMul CoordinateRing threeTorsionAlgebra := Algebra.toSMul

/-- Evaluation at the nine universal sections, indexed by `SecIdx`. -/
def secPhi : threeTorsionAlgebra →+* SecCoord :=
  RingHom.pi fun i => (Pi.evalRingHom _ (ofIdx i)).comp totalPhi

@[simp] theorem secPhi_apply (z : threeTorsionAlgebra) (i : SecIdx) :
    secPhi z i = totalPhi z (ofIdx i) := rfl

theorem secPhi_injective : Function.Injective secPhi := by
  intro z w h
  refine totalPhi_injective ?_
  funext g
  have := congrFun h (toIdx g)
  simpa only [secPhi_apply, ofIdx_toIdx] using! this

theorem secPhi_surjective : Function.Surjective secPhi := by
  intro f
  obtain ⟨z, hz⟩ := totalPhi_surjective (fun g => f (toIdx g))
  refine ⟨z, ?_⟩
  funext i
  have := congrFun hz (ofIdx i)
  rw [secPhi_apply, this, toIdx_ofIdx]

theorem secPhi_algebraMap (r : CoordinateRing) :
    secPhi (algebraMap CoordinateRing threeTorsionAlgebra r)
      = algebraMap CoordinateRing SecCoord r := by
  funext i
  rw [secPhi_apply, totalPhi_algebraMap]
  rfl

/-- Evaluation at the nine universal sections, as an isomorphism of
`CoordinateRing`-algebras onto the functions on the index group. -/
def secAlgEquiv : threeTorsionAlgebra ≃ₐ[CoordinateRing] SecCoord :=
  -- Mathlib Dec 2026: building the `AlgHom` first makes Lean unfold `SecCoord` to fill the new
  -- `map_smul'` field and time out; start from the ring equivalence instead (same map).
  AlgEquiv.ofCommutes (e := RingEquiv.ofBijective secPhi ⟨secPhi_injective, secPhi_surjective⟩)
    secPhi_algebraMap

@[simp] theorem secAlgEquiv_apply (z : threeTorsionAlgebra) :
    secAlgEquiv z = secPhi z := rfl

/-! ## The group scheme structure on `E[3]` -/

/-- **The three-torsion of the universal family is a finite group scheme**: its
coordinate algebra carries the Hopf structure obtained by transporting, along
the splitting `secAlgEquiv`, the group law of the nine sections — which is the
chord–tangent law of the universal curve (`addAffIdx_spec`). -/
noncomputable instance threeTorsionHopf :
    HopfAlgebra CoordinateRing threeTorsionAlgebra :=
  HopfTransport.transportHopfAlgebra secAlgEquiv

instance : Algebra.FiniteType CoordinateRing threeTorsionAlgebra :=
  Algebra.FiniteType.of_surjective secAlgEquiv.symm.toAlgHom secAlgEquiv.symm.surjective

/-- `E[3]`, as an affine group scheme over the fine level-three base. -/
def threeTorsionGroupScheme : AffineGroupHopf CoordinateRing where
  Coord := threeTorsionAlgebra

/-- The constant group scheme `(ℤ/3ℤ)²_S` over the fine level-three base. -/
def constantLevelGroupScheme' : AffineGroupHopf CoordinateRing where
  Coord := LevelCoord

@[simp] theorem threeTorsionGroupScheme_Coord :
    threeTorsionGroupScheme.Coord = threeTorsionAlgebra := rfl

@[simp] theorem constantLevelGroupScheme'_Coord :
    constantLevelGroupScheme'.Coord = LevelCoord := rfl

/-! ## The splitting is a morphism of Hopf algebras -/

-- Mathlib Dec 2026: instance search for the transported coalgebra structure on this product ring
-- times out; read it (and its additive structure) off the Hopf algebra structure directly.
local instance : AddCommMonoid threeTorsionAlgebra := NonUnitalNonAssocSemiring.toAddCommMonoid
local instance : Module CoordinateRing threeTorsionAlgebra := Algebra.toModule
local instance : CoalgebraStruct CoordinateRing threeTorsionAlgebra :=
  threeTorsionHopf.toBialgebra.toCoalgebra.toCoalgebraStruct

/-- Evaluation at the nine sections is a morphism of Hopf algebras: by
construction, the group law of `E[3]` is the group law of the nine sections. -/
def secBialg : threeTorsionAlgebra →ₐc[CoordinateRing] SecCoord :=
  HopfTransport.transportBialgHom secAlgEquiv

@[simp] theorem secBialg_apply (z : threeTorsionAlgebra) : secBialg z = secPhi z := rfl

/-! ## The universal basis as a morphism of group schemes -/

/-- **The morphism of group schemes `(ℤ/3ℤ)²_S ⟶ E[3]` induced by the two
universal level-three sections.**  On coordinate algebras it is evaluation at
the nine sections `mP + nQ`, followed by the relabelling `(m,n) ↦ mP + nQ`,
which is a group isomorphism for the curve's own addition law
(`secIdxEquiv`). -/
def levelBasisGroupHom :
    AffineGroupHopf.Hom constantLevelGroupScheme' threeTorsionGroupScheme :=
  BialgHom.comp (ConstantGroupHopf.congrBialg secIdxEquiv) secBialg

theorem levelBasisGroupHom_apply (z : threeTorsionAlgebra) (g : ZMod 3 × ZMod 3) :
    levelBasisGroupHom z g = totalPhi z g := by
  have h : levelBasisGroupHom z g = totalPhi z (ofIdx (toIdx g)) := rfl
  rw [h, ofIdx_toIdx]

/-- **The universal level-three basis is an isomorphism of group schemes.** -/
theorem levelBasisGroupHom_isIso :
    AffineGroupHopf.Hom.IsIsomorphism levelBasisGroupHom := by
  constructor
  · intro z w h
    refine totalPhi_injective ?_
    funext g
    rw [← levelBasisGroupHom_apply, ← levelBasisGroupHom_apply, h]
  · intro f
    obtain ⟨z, hz⟩ := totalPhi_surjective (fun g => f g)
    refine ⟨z, ?_⟩
    funext g
    rw [levelBasisGroupHom_apply, hz]

/-- The morphism is the evaluation map of the nine universal sections used in
`StandardModularFineLevelThreeGroupScheme`; in particular the underlying map of
schemes is `levelBasisMorphism`. -/
theorem levelBasisGroupHom_eq_totalPhi (z : threeTorsionAlgebra) :
    (levelBasisGroupHom z : ZMod 3 × ZMod 3 → CoordinateRing) = totalPhi z :=
  funext fun g => levelBasisGroupHom_apply z g

/-! ## Fibrewise interpretation -/

section Fibre

variable {K : Type*} [Field K] [DecidableEq K] (phi : CoordinateRing →+* K)

/-- The universal section indexed by `i : SecIdx`, in the fibre over `phi`. -/
def fibreSectionOf (i : SecIdx) : (fibreCurve phi).toAffine.Point :=
  fibreSectionAt phi (ofIdx i)

/-- **The ring-level chord–tangent law of the nine sections is the addition of
points in every field-valued fibre.**  This consumes the fibrewise injectivity,
cardinality and surjectivity results of the fibre-basis module. -/
theorem fibreSectionOf_addIdx (i j : SecIdx) :
    fibreSectionOf phi (addIdx i j) = fibreSectionOf phi i + fibreSectionOf phi j := by
  have hof : ∀ i j : SecIdx, ofIdx (addIdx i j) = ofIdx i + ofIdx j := by decide
  rw [fibreSectionOf, fibreSectionOf, fibreSectionOf, hof, fibreSectionAt_add]

/-- Fibrewise, the nine sections are exactly the three-torsion of the fibre. -/
theorem fibreSectionOf_range :
    Set.range (fibreSectionOf phi) = (fibreThreeTorsion phi : Set _) := by
  have h : Set.range (fibreSectionOf phi) = Set.range (fibreSectionAt phi) := by
    refine Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ofIdx i, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨toIdx g, by rw [fibreSectionOf, ofIdx_toIdx]⟩
  rw [h]
  have h2 : Set.range (fibreSectionAt phi) = Set.range (fibreSectionAtHom phi) := rfl
  rw [h2]
  exact fibreSectionAtHom_range phi

end Fibre

/-! ## Arbitrary base change of the group law -/

section BaseChange

variable {A : Type*} [CommRing A] (phi : CoordinateRing →+* A)

/-- **The chord–tangent addition table of the nine universal sections is
preserved by an arbitrary base change** (affine sum). -/
theorem addAffIdx_spec_baseChange_inr {i j k : Fin 4 × Bool}
    (h : addAffIdx i j = Sum.inr k) :
    (phi (secX k) + phi (secX i) + phi (secX j)) * phi (slopeDen i j) ^ 2
        = phi (slopeNum i j) ^ 2 + phi a1 * phi (slopeNum i j) * phi (slopeDen i j)
      ∧ (phi (secY k) + phi a1 * phi (secX k) + phi a3 + phi (secY i))
          * phi (slopeDen i j)
        = -(phi (slopeNum i j) * (phi (secX k) - phi (secX i))) :=
  IsChordSum_map_inr phi (h ▸ addAffIdx_spec i j)

/-- **The chord–tangent addition table of the nine universal sections is
preserved by an arbitrary base change** (sum equal to the origin). -/
theorem addAffIdx_spec_baseChange_inl {i j : Fin 4 × Bool}
    (h : addAffIdx i j = Sum.inl ()) :
    phi (secX i) = phi (secX j) ∧
      phi (secY i) + phi (secY j) + phi a1 * phi (secX i) + phi a3 = 0 :=
  IsChordSum_map_inl phi (h ▸ addAffIdx_spec i j)

end BaseChange

end

end StandardModularFineLevelThreeScheme
end VasiuICM

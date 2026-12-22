import RequestProject.Vasiu.StandardModularFineLevelThreeWeilPairing
import RequestProject.Vasiu.StandardModularFineLevelThreeGroupSchemeBaseChange

/-!
# The level-three group-scheme structure under arbitrary base change

`StandardModularFineLevelThreeGroupSchemeStructure` equips the three-torsion
`E[3]` of the universal fine level-three family with an actual finite group
scheme structure over the base `S = Spec CoordinateRing` and constructs the
isomorphism of group schemes

`levelBasisGroupHom : (ℤ/3ℤ)²_S ⟶ E[3]`

induced by the two universal sections.  This module carries out the same
construction for an **arbitrary split three-torsion datum** `D` over an
arbitrary base ring `R`, and applies it to the base change of the universal
datum along an arbitrary ring homomorphism `φ : CoordinateRing →+* R'`.  The
conclusion is that the formation of the group scheme `E[3]`, of the constant
group scheme, and of the universal basis morphism between them, all commute
with arbitrary base change, and that the base-changed morphism is again an
isomorphism of group schemes.

## Main declarations

* `genThreeTorsionGroupScheme`, `genConstantLevelGroupScheme`: `E[3]` and
  `(ℤ/3ℤ)²` as affine group schemes over the base of an arbitrary split
  three-torsion datum;
* `genLevelBasisGroupHom`, `genLevelBasisGroupHom_isIso`: the basis morphism and
  the proof that it is an isomorphism, for an arbitrary datum;
* `levelBasisGroupHom_baseChange`: **the universal basis morphism commutes with
  arbitrary base change**;
* `baseChangedLevelBasisGroupHom_isIso`: the base-changed morphism is again an
  isomorphism of group schemes.
-/

namespace VasiuICM
namespace StandardModularFineLevelThreeScheme

open ThreeTorsionSplitAlgebra ConstantGroupHopf

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option maxRecDepth 8000

section General

variable {R : Type} [CommRing R] (D : TorsionData R)

/-- Evaluation at the nine sections of `D`, indexed by the group `SecIdx` of the
nine sections. -/
def genSecPhi : genTotalAlgebra D →+* ConstantGroupHopf.Coord R SecIdx :=
  Pi.ringHom fun i => (Pi.evalRingHom _ (ofIdx i)).comp (genTotalPhi D)

@[simp] theorem genSecPhi_apply (z : genTotalAlgebra D) (i : SecIdx) :
    genSecPhi D z i = genTotalPhi D z (ofIdx i) := rfl

theorem genSecPhi_injective : Function.Injective (genSecPhi D) := by
  intro z w h
  refine genTotalPhi_injective D ?_
  funext g
  have := congrFun h (toIdx g)
  simpa only [genSecPhi_apply, ofIdx_toIdx] using! this

theorem genSecPhi_surjective : Function.Surjective (genSecPhi D) := by
  intro f
  obtain ⟨z, hz⟩ := genTotalPhi_surjective D (fun g => f (toIdx g))
  refine ⟨z, ?_⟩
  funext i
  have := congrFun hz (ofIdx i)
  rw [genSecPhi_apply, this, toIdx_ofIdx]

theorem evalPt_algebraMap (i : Fin 4 × Bool) (r : R) :
    D.evalPt i (algebraMap R D.Alg r) = r :=
  D.evalPt_am i r

theorem genTotalPhi_algebraMap (r : R) :
    genTotalPhi D (algebraMap R (genTotalAlgebra D) r) = fun _ => r := by
  funext g
  rcases hi : toIdx g with u | i
  · rw [genTotalPhi_apply_inl D _ g hi]; rfl
  · rw [genTotalPhi_apply_inr D _ g i hi]
    exact evalPt_algebraMap D i r

theorem genSecPhi_algebraMap (r : R) :
    genSecPhi D (algebraMap R (genTotalAlgebra D) r)
      = algebraMap R (ConstantGroupHopf.Coord R SecIdx) r := by
  funext i
  rw [genSecPhi_apply, genTotalPhi_algebraMap]
  rfl

/-- Evaluation at the nine sections of `D`, as an isomorphism of `R`-algebras
onto the functions on the index group. -/
def genSecAlgEquiv : genTotalAlgebra D ≃ₐ[R] ConstantGroupHopf.Coord R SecIdx :=
  AlgEquiv.ofBijective
    { genSecPhi D with commutes' := genSecPhi_algebraMap D }
    ⟨genSecPhi_injective D, genSecPhi_surjective D⟩

@[simp] theorem genSecAlgEquiv_apply (z : genTotalAlgebra D) :
    genSecAlgEquiv D z = genSecPhi D z := rfl

/-- **The three-torsion of a split three-torsion datum is a finite group
scheme** over its base: the Hopf structure is the group law of the nine
sections, transported along the splitting `genSecAlgEquiv`. -/
def genThreeTorsionGroupScheme : AffineGroupHopf R where
  Coord := genTotalAlgebra D
  hopfCoord := HopfTransport.transportHopfAlgebra (genSecAlgEquiv D)
  finiteTypeCoord :=
    Algebra.FiniteType.of_surjective (genSecAlgEquiv D).symm.toAlgHom
      (genSecAlgEquiv D).symm.surjective

/-- The constant group scheme `(ℤ/3ℤ)²` over an arbitrary base ring. -/
def genConstantLevelGroupScheme (R : Type) [CommRing R] : AffineGroupHopf R where
  Coord := ConstantGroupHopf.Coord R (ZMod 3 × ZMod 3)

/-- **The morphism of group schemes `(ℤ/3ℤ)² ⟶ E[3]`** induced by the two
sections `P` and `Q` of a split three-torsion datum. -/
def genLevelBasisGroupHom :
    AffineGroupHopf.Hom (genConstantLevelGroupScheme R) (genThreeTorsionGroupScheme D) :=
  BialgHom.comp (ConstantGroupHopf.congrBialg secIdxEquiv)
    (HopfTransport.transportBialgHom (genSecAlgEquiv D))

theorem genLevelBasisGroupHom_apply (z : genTotalAlgebra D) (g : ZMod 3 × ZMod 3) :
    genLevelBasisGroupHom D z g = genTotalPhi D z g := by
  have h : genLevelBasisGroupHom D z g = genTotalPhi D z (ofIdx (toIdx g)) := rfl
  rw [h, ofIdx_toIdx]

/-- **The basis morphism of an arbitrary split three-torsion datum is an
isomorphism of group schemes.** -/
theorem genLevelBasisGroupHom_isIso :
    AffineGroupHopf.Hom.IsIsomorphism (genLevelBasisGroupHom D) := by
  constructor
  · intro z w h
    refine genTotalPhi_injective D ?_
    funext g
    rw [← genLevelBasisGroupHom_apply, ← genLevelBasisGroupHom_apply, h]
  · intro f
    obtain ⟨z, hz⟩ := genTotalPhi_surjective D (fun g => f g)
    refine ⟨z, ?_⟩
    funext g
    rw [genLevelBasisGroupHom_apply, hz]

end General

/-! ## The universal family and its base changes -/

section Universal

/-- For the universal datum the general construction is the one of
`StandardModularFineLevelThreeGroupSchemeStructure`. -/
theorem genLevelBasisGroupHom_universal (z : threeTorsionAlgebra) (g : ZMod 3 × ZMod 3) :
    genLevelBasisGroupHom universalTorsionData z g = levelBasisGroupHom z g := by
  rw [genLevelBasisGroupHom_apply, levelBasisGroupHom_apply]
  rfl

variable {R' : Type} [CommRing R'] (φ : CoordinateRing →+* R')

/-- **The universal level-three basis morphism commutes with arbitrary base
change.**  Transporting a function on `E[3]` along `φ` and evaluating at the
nine sections of the base-changed family gives the same result as evaluating
first and applying `φ`. -/
theorem levelBasisGroupHom_baseChange (z : threeTorsionAlgebra) (g : ZMod 3 × ZMod 3) :
    genLevelBasisGroupHom (universalTorsionData.mapData φ)
        (genTotalBaseChange universalTorsionData φ z) g
      = φ (levelBasisGroupHom z g) := by
  rw [genLevelBasisGroupHom_apply, levelBasisGroupHom_apply]
  exact congrFun (totalPhi_baseChange φ z) g

/-- **The base-changed universal basis is again an isomorphism of group
schemes.** -/
theorem baseChangedLevelBasisGroupHom_isIso :
    AffineGroupHopf.Hom.IsIsomorphism
      (genLevelBasisGroupHom (universalTorsionData.mapData φ)) :=
  genLevelBasisGroupHom_isIso _

end Universal

end

end StandardModularFineLevelThreeScheme
end VasiuICM

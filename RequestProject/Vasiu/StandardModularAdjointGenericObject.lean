import RequestProject.Vasiu.StandardModularDeckInvolution
import RequestProject.Vasiu.StandardModularExactGenericObjects

/-!
# The algebraic deck-invariant quotient candidate

This module constructs `Spec R^σ`, its finite cover from the actual fine
level-three affine scheme `Spec R`, and the affine invariant-quotient universal
property. It proves that this algebraic cover is not an isomorphism.

The historical names `adjointGenericObject` and `coverToAdjointHom` are retained
for compatibility. They do NOT certify that this scheme is the canonical model
for the actual PGL₂ datum at the image of the principal-three level. That
identification requires a compatible adjoint Hodge domain, actual complex
uniformization, and the actual projection square; none is proved here.

Va3_src/Va3_2003.tex §3.2.7(2) uses the image level in the adjoint replacement;
Lemma 6.2.3 and Vasiu_integral_models_streamlined.tex §8.1 consume a finite
Shimura morphism. Those references do not identify this particular invariant
ring with that morphism. In particular, central GL₂→PGL₂ passage is not proved
here to forget Weil-pairing components. Equality of the deck-group order with
the order of the unrelated SL₂→PGL₂ kernel μ₂ supplies no such identification.

The actual point/kernel/level lifting and the bijective quotient projection
for the produced descended Hodge action are checked separately in
`AdjointPrincipalThreeQuotientProjection`. Identifying an independently
specified adjoint datum/domain remains separate. No inconsistency follows
from this module's non-isomorphism result alone.
-/

noncomputable section

-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 200000

namespace VasiuICM
namespace StandardModularAdjointGenericObject

open CategoryTheory AlgebraicGeometry
open StandardModularFineLevelThreeScheme StandardModularDeckInvolution
open ModularCurveLiteralSemantics StandardModularLevelThreeGenericScheme
open StandardModularExactGenericObjects

-- Pin the native self-module on the quotient before localization instance
-- search. This is exactly the semiring's multiplication action, not a
-- transported scalar structure.
local instance nativeAffineRingSelfModule : Module AffineRing AffineRing :=
  Semiring.toModule

local instance nativeAffineRingSelfDistribMulAction :
    DistribMulAction AffineRing AffineRing :=
  nativeAffineRingSelfModule.toDistribMulAction



/-! ## The ring of deck invariants -/

/-- The historical adjoint candidate coordinate ring: the invariants `R^σ` of the deck
involution on the fine level-three coordinate ring. -/
def adjointSubalgebra : Subalgebra ℚ CoordinateRing :=
  AlgHom.equalizer sigmaAlg (AlgHom.id ℚ CoordinateRing)

theorem mem_adjointSubalgebra_iff (x : CoordinateRing) :
    x ∈ adjointSubalgebra ↔ sigmaRingHom x = x :=
  AlgHom.mem_equalizer _ _ x

theorem two_isUnit : IsUnit (2 : CoordinateRing) := by
  have h2 : algebraMap ℚ CoordinateRing 2 = (2 : CoordinateRing) :=
    map_ofNat (algebraMap ℚ CoordinateRing) 2
  have hu : IsUnit (algebraMap ℚ CoordinateRing (2 : ℚ)) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (algebraMap ℚ CoordinateRing)
  rwa [h2] at hu

/-- The coordinate `C` is **not** deck invariant: the adjoint ring is a proper
subring of the cover ring. -/
theorem c_not_mem_adjointSubalgebra : c ∉ adjointSubalgebra := by
  intro hmem
  rw [mem_adjointSubalgebra_iff, sigmaRingHom_c] at hmem
  have h2c : (2 : CoordinateRing) * c = 0 := by linear_combination -hmem
  exact c_isUnit.ne_zero (two_isUnit.mul_right_eq_zero.mp h2c)

/-- The inverse of the coordinate `C`. -/
def cInv : CoordinateRing := ↑(c_isUnit.unit⁻¹)

theorem c_mul_cInv : c * cInv = 1 := c_isUnit.unit.mul_inv

/-- The deck involution negates `C⁻¹`, since it negates `C`. -/
theorem sigmaRingHom_cInv : sigmaRingHom cInv = -cInv := by
  have h1 : sigmaRingHom c * sigmaRingHom cInv = 1 := by
    rw [← map_mul, c_mul_cInv, map_one]
  rw [sigmaRingHom_c] at h1
  have h2 : (-c) * (-cInv) = 1 := by
    rw [neg_mul_neg]; exact c_mul_cInv
  calc sigmaRingHom cInv = ((-cInv) * (-c)) * sigmaRingHom cInv := by
        rw [mul_comm (-cInv) (-c), h2, one_mul]
    _ = (-cInv) * ((-c) * sigmaRingHom cInv) := by ring
    _ = -cInv := by rw [h1, mul_one]

/-! ## Finiteness of the cover over the adjoint ring -/

theorem sigmaRingHom_smul (q : ℚ) (x : CoordinateRing) :
    sigmaRingHom (q • x) = q • sigmaRingHom x := by
  exact map_smul sigmaAlg q x

/-- Every element of the cover ring is an `R^σ`-combination of `1` and `C`:
the invariant / anti-invariant decomposition, with the anti-invariant part
written as (invariant)·`C`.  Concretely `R = R^σ·1 + R^σ·C`. -/
theorem span_one_c_eq_top :
    Submodule.span adjointSubalgebra ({1, c} : Set CoordinateRing) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hinv : sigmaRingHom ((2 : ℚ)⁻¹ • (x + sigmaRingHom x)) =
      (2 : ℚ)⁻¹ • (x + sigmaRingHom x) := by
    rw [sigmaRingHom_smul, map_add, sigmaRingHom_sigmaRingHom]
    congr 1
    ring
  have hwanti : sigmaRingHom ((2 : ℚ)⁻¹ • (x - sigmaRingHom x)) =
      -((2 : ℚ)⁻¹ • (x - sigmaRingHom x)) := by
    rw [sigmaRingHom_smul, map_sub, sigmaRingHom_sigmaRingHom, ← smul_neg]
    congr 1
    ring
  set u : CoordinateRing := (2 : ℚ)⁻¹ • (x + sigmaRingHom x) with hu
  set w : CoordinateRing := (2 : ℚ)⁻¹ • (x - sigmaRingHom x) with hw
  have hamem : (w * c * cInv ^ 2) ∈ adjointSubalgebra := by
    rw [mem_adjointSubalgebra_iff, map_mul, map_mul, hwanti, sigmaRingHom_c, pow_two,
      map_mul, sigmaRingHom_cInv]
    ring
  have humem : u ∈ adjointSubalgebra := (mem_adjointSubalgebra_iff u).mpr hinv
  have hac : (w * c * cInv ^ 2) * c = w := by
    calc (w * c * cInv ^ 2) * c = w * (c * cInv) ^ 2 := by ring
      _ = w := by rw [c_mul_cInv, one_pow, mul_one]
  have hsum : u + w = x := by
    rw [hu, hw, ← smul_add]
    have h2 : (x + sigmaRingHom x) + (x - sigmaRingHom x) = (2 : ℚ) • x := by
      rw [show ((2 : ℚ) • x) = (2 : CoordinateRing) * x by
        simp [Algebra.smul_def, map_ofNat]]
      ring
    rw [h2, smul_smul]
    norm_num
  refine Submodule.mem_span_pair.mpr
    ⟨⟨u, humem⟩, ⟨w * c * cInv ^ 2, hamem⟩, ?_⟩
  have hsmul1 : (⟨u, humem⟩ : adjointSubalgebra) • (1 : CoordinateRing) = u := by
    change u * (1 : CoordinateRing) = u
    ring
  have hsmul2 : (⟨w * c * cInv ^ 2, hamem⟩ : adjointSubalgebra) • c = w := by
    change (w * c * cInv ^ 2) * c = w
    exact hac
  rw [hsmul1, hsmul2, hsum]

/-- **The cover is a finite module over the adjoint ring** (spanned by `1` and
`C`): the cover-to-adjoint morphism is a finite morphism. -/
instance coverToAdjoint_module_finite : Module.Finite adjointSubalgebra CoordinateRing := by
  classical
  refine ⟨⟨{1, c}, ?_⟩⟩
  have hset : ((({1, c} : Finset CoordinateRing) : Set CoordinateRing)) =
      ({1, c} : Set CoordinateRing) := by simp
  rw [hset]
  exact span_one_c_eq_top

/-- Consequently the cover ring is integral over the adjoint ring. -/
instance coverToAdjoint_isIntegral : Algebra.IsIntegral adjointSubalgebra CoordinateRing :=
  Algebra.IsIntegral.of_finite _ _

/-! ## The quotient universal property, ring form -/

/-- **The actual quotient universal property of the deck invariants.**  A ring
homomorphism into the cover ring which is invariant under the deck involution
factors uniquely through the adjoint ring. -/
theorem adjoint_universal_property_ring {T : Type} [CommRing T] (h : T →+* CoordinateRing)
    (hinv : sigmaRingHom.comp h = h) :
    ∃! h' : T →+* adjointSubalgebra,
      (adjointSubalgebra.val : adjointSubalgebra →ₐ[ℚ] CoordinateRing).toRingHom.comp h' = h := by
  have hmem : ∀ t : T, h t ∈ adjointSubalgebra := by
    intro t
    rw [mem_adjointSubalgebra_iff]
    exact congrArg (fun g : T →+* CoordinateRing => g t) hinv
  refine ⟨h.codRestrict adjointSubalgebra.toSubring hmem, ?_, ?_⟩
  · ext t
    rfl
  · intro h'' hh''
    refine RingHom.ext fun t => Subtype.ext ?_
    exact congrArg (fun g : T →+* CoordinateRing => g t) hh''

/-! ## The invariant quotient candidate over the arithmetic generic base -/

/-- The cover-to-adjoint inclusion of coordinate rings. -/
def coverRingHom : CommRingCat.of adjointSubalgebra ⟶ CommRingCat.of CoordinateRing :=
  CommRingCat.ofHom
    (adjointSubalgebra.val : adjointSubalgebra →ₐ[ℚ] CoordinateRing).toRingHom

/-- The deck involution as an automorphism of the cover scheme. -/
def deckSchemeAut :
    Spec (CommRingCat.of CoordinateRing) ⟶ Spec (CommRingCat.of CoordinateRing) :=
  Spec.map (CommRingCat.ofHom sigmaRingHom)

variable (p : ℕ) (hp : p.Prime)

/-- The structure morphism of the adjoint generic scheme over Va3's arithmetic
generic base at the modular reflex prime. -/
def adjointStructureMorphism :
    Spec (CommRingCat.of adjointSubalgebra) ⟶
      ICMGeometry.genericBase ((basePrime p hp).localRing) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ adjointSubalgebra)) ≫ ratToGenericBase p hp

/-- The historical adjoint candidate object: the spectrum of deck invariants
over the modular arithmetic generic base. Its wrapper and datum token do not
prove canonical-model or actual image-level uniformization compatibility. -/
def adjointGenericObject :
    GenericShimuraVariety (boundary.reflexField (.adjoint)) (basePrime p hp) where
  testClass := ICMGeometry.HealthyRegularTestClass.smoothTestClass _
  carrier := Spec (CommRingCat.of adjointSubalgebra)
  structureMorphism := adjointStructureMorphism p hp

@[simp] theorem adjointGenericObject_carrier :
    (adjointGenericObject p hp).carrier = Spec (CommRingCat.of adjointSubalgebra) := rfl

/-- The concrete deck-quotient morphism, under its historical name.
Identification with the Shimura morphism of Va3 §3.2.7(2) is not proved here. -/
def coverToAdjointHom :
    Spec (CommRingCat.of CoordinateRing) ⟶ Spec (CommRingCat.of adjointSubalgebra) :=
  Spec.map coverRingHom

/-- The cover-to-adjoint morphism coequalizes the deck involution. -/
theorem coverToAdjointHom_deck_invariant :
    deckSchemeAut ≫ coverToAdjointHom = coverToAdjointHom := by
  rw [coverToAdjointHom, deckSchemeAut, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => ?_
  have hx : sigmaRingHom (x : CoordinateRing) = (x : CoordinateRing) :=
    (mem_adjointSubalgebra_iff _).mp x.2
  simpa [coverRingHom] using! hx

/-- The cover-to-adjoint morphism is a morphism over the modular arithmetic
generic base. -/
theorem coverToAdjointHom_over :
    coverToAdjointHom ≫ (adjointGenericObject p hp).structureMorphism =
      (coverGenericObject p hp).structureMorphism := by
  have hring : CommRingCat.ofHom (algebraMap ℚ adjointSubalgebra) ≫ coverRingHom =
      CommRingCat.ofHom (algebraMap ℚ CoordinateRing) := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun q => rfl
  show Spec.map coverRingHom ≫
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ adjointSubalgebra)) ≫ ratToGenericBase p hp) =
    StandardModularFineLevelThreeScheme.scheme.hom ≫ ratToGenericBase p hp
  rw [← Category.assoc, ← Spec.map_comp, hring]
  rfl

/-! ## The quotient universal property, scheme form -/

/-- **The actual quotient universal property at the level of schemes**, for
affine targets: a morphism out of the cover which coequalizes the deck
involution factors uniquely through the adjoint generic scheme. -/
theorem adjoint_universal_property_affine (T : CommRingCat)
    (g : Spec (CommRingCat.of CoordinateRing) ⟶ Spec T)
    (hg : deckSchemeAut ≫ g = g) :
    ∃! g' : Spec (CommRingCat.of adjointSubalgebra) ⟶ Spec T,
      coverToAdjointHom ≫ g' = g := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  have hφ : CommRingCat.Hom.hom (φ ≫ CommRingCat.ofHom sigmaRingHom) = φ.hom := by
    have h := hg
    rw [deckSchemeAut, ← Spec.map_comp] at h
    exact congrArg CommRingCat.Hom.hom (Spec.map_inj.mp h)
  have hmem : ∀ t : T, φ.hom t ∈ adjointSubalgebra := by
    intro t
    rw [mem_adjointSubalgebra_iff]
    exact congrArg (fun f : T →+* CoordinateRing => f t) hφ
  refine ⟨Spec.map (CommRingCat.ofHom (φ.hom.codRestrict adjointSubalgebra.toSubring hmem)), ?_, ?_⟩
  · show coverToAdjointHom ≫
      Spec.map (CommRingCat.ofHom (φ.hom.codRestrict adjointSubalgebra.toSubring hmem)) =
      Spec.map φ
    rw [coverToAdjointHom, ← Spec.map_comp]
    congr 1
  · intro g' hg'
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective g'
    rw [coverToAdjointHom, ← Spec.map_comp] at hg'
    have hcomp := Spec.map_inj.mp hg'
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    refine RingHom.ext fun t => ?_
    apply Subtype.ext
    exact congrArg (fun f : T →+* CoordinateRing => f t)
      (congrArg CommRingCat.Hom.hom hcomp)

/-! ## The concrete invariant quotient morphism is not an isomorphism -/

/-- The constructed deck-quotient morphism is not an isomorphism. This proves
a property of the chosen algebraic candidate, not its identification with the
canonical adjoint Shimura model or noninjectivity on complex points. -/
theorem coverToAdjointHom_not_isIso : ¬ IsIso coverToAdjointHom := by
  intro hiso
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (inv coverToAdjointHom)
  have hid : coverToAdjointHom ≫ inv coverToAdjointHom =
      𝟙 (Spec (CommRingCat.of CoordinateRing)) := IsIso.hom_inv_id _
  rw [← hψ, coverToAdjointHom, ← Spec.map_comp] at hid
  have hring : ψ ≫ coverRingHom = 𝟙 (CommRingCat.of CoordinateRing) := by
    apply Spec.map_inj.mp
    simpa using! hid
  have hc : (coverRingHom.hom (ψ.hom c) : CoordinateRing) = c :=
    congrArg (fun f : CoordinateRing →+* CoordinateRing => f c)
      (congrArg CommRingCat.Hom.hom hring)
  have : c ∈ adjointSubalgebra := by
    rw [← hc]
    exact (ψ.hom c).2
  exact c_not_mem_adjointSubalgebra this

end StandardModularAdjointGenericObject
end VasiuICM

#print axioms VasiuICM.StandardModularAdjointGenericObject.coverToAdjoint_module_finite

#print axioms VasiuICM.StandardModularAdjointGenericObject.adjointGenericObject

#print axioms VasiuICM.StandardModularAdjointGenericObject.coverToAdjointHom_deck_invariant

#print axioms VasiuICM.StandardModularAdjointGenericObject.coverToAdjointHom_over

#print axioms VasiuICM.StandardModularAdjointGenericObject.adjoint_universal_property_affine

#print axioms VasiuICM.StandardModularAdjointGenericObject.coverToAdjointHom_not_isIso

import RequestProject.Vasiu.StandardModularIntegralComponentBase
import RequestProject.Concrete.GlobalFpqcTorsorQuotient
import RequestProject.Vasiu.ModularCurveLiteralSemantics

/-!
# The cyclotomic component-base torsor and scheme quotient

The canonical map A tensor_R A -> product_G A is proved bijective using the
basis 1,zeta and the unit 2*zeta+1. General-target fpqc descent then proves
that Spec R is the categorical quotient of Spec A by conjugation.

The final constructions produce Va3FiniteGaloisBase over IntLocalizedAt p hp
and over the exact ModularCurveLiteralSemantics.basePrime local ring. Their
integral and generic actions commute with the actual generic inclusion.

These are component-splitting arithmetic bases. They are not silently
identified with Vasiu's reflex-generated extension, and no generic component
comparison C or complete modular source producer is asserted.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
open TensorProduct
namespace VasiuICM.StandardModularIntegralComponentBase
variable (R : Type) [CommRing R] [Nontrivial R]
local notation "A" => Extension R
local notation "G" => galoisGroup R
local notation "z" => AdjoinRoot.root (polynomial R)

local instance : IsGaloisGroup G R A := isGaloisGroup R

def sigma : G := ⟨conjugation R, Subgroup.mem_zpowers _⟩

theorem sigma_smul_root : sigma R • z = -z-1 := conjugationHom_root R

theorem group_cases (g : G) : g = 1 ∨ g = sigma R := by
  classical
  have ho : orderOf (conjugation R) = 2 :=
    orderOf_eq_prime (conjugation_sq R) (conjugation_ne_id R)
  have hf : IsOfFinOrder (conjugation R) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, conjugation_sq R⟩
  obtain ⟨n, hn, he⟩ := Finset.mem_image.mp
    (hf.mem_zpowers_iff_mem_range_orderOf.mp g.property)
  rw [ho, Finset.mem_range] at hn
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · left; apply Subtype.ext; simpa using he.symm
  · right; apply Subtype.ext; simpa [sigma] using he.symm

theorem rootDifference_unit (h3 : IsUnit (3 : R)) : IsUnit (2*z+1) := by
  have hs : (2*z+1)^2 = -(3 : A) := by
    linear_combination 4 * root_relation R
  have hu : IsUnit (-(3 : A)) := by
    simpa only [map_ofNat] using (h3.map (algebraMap R A)).neg
  apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
  rw [hs]
  exact hu

theorem tensor_expansion (x : A ⊗[R] A) :
    ∃ a b : A, x = a ⊗ₜ[R] (1 : A) + b ⊗ₜ[R] z := by
  induction x with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul a b =>
    refine ⟨(basis R).repr b 0 • a, (basis R).repr b 1 • a, ?_⟩
    conv_lhs => rw [expansion R b]
    rw [tmul_add, ← smul_tmul, ← smul_tmul]
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d, by simp only [add_tmul]; abel⟩

theorem cyclotomic_torsor (h3 : IsUnit (3 : R)) :
    FiniteGroupQuotient.IsFiniteGroupTorsor R A G := by
  let f := FiniteGroupQuotient.torsorMap R A G
  have hf (a b : A) (g : G) :
      f (a ⊗ₜ[R] (1 : A) + b ⊗ₜ[R] z) g = a+b*(g • z) := by
    simp only [f, map_add, Pi.add_apply, FiniteGroupQuotient.torsorMap_tmul,
      smul_one, mul_one]
  obtain ⟨u, hu⟩ := rootDifference_unit R h3
  have hinv : (2*z+1) * (↑(u⁻¹) : A) = 1 := by
    rw [← hu, Units.mul_inv]
  constructor
  · apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    obtain ⟨a,b,rfl⟩ := tensor_expansion R x
    have h1 := congrFun hx 1
    have h2 := congrFun hx (sigma R)
    rw [hf] at h1 h2
    rw [sigma_smul_root] at h2
    simp only [mul_one, one_smul] at h1 h2
    have hb0 : b*(2*z+1) = 0 := by linear_combination h1-h2
    have hb : b = 0 := by
      calc
        b = b*((2*z+1)*(↑(u⁻¹) : A)) := by rw [hinv, mul_one]
        _ = 0 := by rw [← mul_assoc, hb0, zero_mul]
    have ha : a = 0 := by simpa [hb] using h1
    simp [ha,hb]
  · intro y
    let b : A := (y 1-y (sigma R)) * (↑(u⁻¹) : A)
    let a : A := y 1-b*z
    refine ⟨a ⊗ₜ[R] (1 : A) + b ⊗ₜ[R] z, ?_⟩
    have hb : b*(2*z+1) = y 1-y (sigma R) := by
      calc
        _ = (y 1-y (sigma R))*((2*z+1)*(↑(u⁻¹) : A)) := by dsimp [b]; ring
        _ = _ := by rw [hinv, mul_one]
    funext g
    rcases group_cases R g with rfl | rfl
    · rw [hf, one_smul]
      dsimp [a]; ring
    · rw [hf, sigma_smul_root]
      dsimp [a]
      linear_combination -hb


open AlgebraicGeometry CategoryTheory Limits FiniteGroupQuotient FiniteLevel

theorem cyclotomic_scheme_quotient (h3 : IsUnit (3 : R)) :
    IsFiniteLevelQuotient (specAction R A G) ⊤ (affineStructMap R A) := by
  have hi (g : G) : (specAction R A G g).toHom ≫ affineStructMap R A =
      affineStructMap R A := AutOver.toHom_over _
  have hff := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R A))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr (faithfullyFlat R))
  apply isFiniteLevelQuotient_of_isGlobalFpqcTorsor
  refine ⟨fun g _ => hi g, inferInstance, hff.1, hff.2, ?_⟩
  intro Z u₁ u₂ hu
  rw [← cancel_epi (pullbackSpecIso R A A).inv]
  refine hom_ext_of_isFiniteGroupTorsor (cyclotomic_torsor R h3) fun g => ?_
  have hgraph : Spec.map (CommRingCat.ofHom (torsorComponent (R := R) g)) ≫
      (pullbackSpecIso R A A).inv =
      torsorGraph (affineStructMap R A) ((specAction R A G g⁻¹).toHom) (hi g⁻¹) := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullbackSpecIso_inv_fst, specMap_torsorComponent_includeLeft]
      exact (torsorGraph_fst _ _ _).symm
    · rw [Category.assoc, pullbackSpecIso_inv_snd, specMap_torsorComponent_includeRight]
      refine Eq.trans ?_ (torsorGraph_snd (affineStructMap R A)
        ((specAction R A G g⁻¹).toHom) (hi g⁻¹)).symm
      rw [specAction_toHom]
      congr 1
  rw [← Category.assoc, ← Category.assoc, hgraph]
  exact hu g⁻¹ (Subgroup.mem_top _)


section FractionFields
variable [IsDomain R] [IsDomain (Extension R)]
local instance : FaithfulSMul R A :=
  (faithfulSMul_iff_algebraMap_injective R A).mpr (structureMap_injective R)
local instance : Algebra (FractionRing R) (FractionRing A) :=
  FractionRing.liftAlgebra R (FractionRing A)
local instance : MulSemiringAction G (FractionRing A) :=
  FractionRing.mulSemiringAction_of_isGaloisGroup G R A
local instance : IsGaloisGroup G (FractionRing R) (FractionRing A) :=
  IsGaloisGroup.toFractionRing G R A

def cyclotomicArithmeticBase : ICMBaseChange.ArithmeticBaseMap R A :=
  ICMBaseChange.ArithmeticBaseMap.ofAlgebra R A

theorem cyclotomicActions_compatible (g : G) :
    (specAction (FractionRing R) (FractionRing A) G g).toHom ≫
      ICMGeometry.genericInclusion A =
    ICMGeometry.genericInclusion A ≫ (specAction R A G g).toHom := by
  simp only [specAction_toHom, ICMGeometry.genericInclusion, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact IsFractionRing.fieldEquivOfAlgEquiv_algebraMap
    (FractionRing R) (FractionRing A) (FractionRing A)
    (MulSemiringAction.toAlgEquiv R A g⁻¹) a

def cyclotomicGaloisBase (h3 : IsUnit (3 : R)) : Va3FiniteGaloisBase R where
  extensionRing := A
  group := G
  base := cyclotomicArithmeticBase R
  finiteBaseMap := by
    apply (IsFinite.SpecMap_iff _).mpr
    exact RingHom.finite_algebraMap.mpr inferInstance
  etaleBaseMap := by
    letI := etale R h3
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    exact RingHom.etale_algebraMap.mpr inferInstance
  surjectiveBaseMap :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R A))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr (faithfullyFlat R))).2
  action := specAction R A G
  genericAction := specAction (FractionRing R) (FractionRing A) G
  genericAction_compatible := cyclotomicActions_compatible R
  action_faithful := by
    intro g h he
    apply inv_injective
    apply (eq_of_smul_eq_smul (α := Extension R))
    intro a
    have hm := congrArg (fun e => e.toHom) he
    simp only [specAction_toHom] at hm
    have hr := Spec.map_inj.mp hm
    exact congrArg (fun f => f.hom a) hr
  base_isQuotient := cyclotomic_scheme_quotient R h3

end FractionFields

def integralCyclotomicGaloisBase (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    Va3FiniteGaloisBase (IntLocalizedAt p hp) :=
  cyclotomicGaloisBase (IntLocalizedAt p hp) (integral_three_unit p hp h)

end VasiuICM.StandardModularIntegralComponentBase

namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics

def modularBasePrimeRingEquiv (p : ℕ) (hp : p.Prime) :
    (basePrime p hp).localRing ≃+* IntLocalizedAt p hp := by
  let v : ReflexPrimeDatum ReflexNumberField.rat :=
    ⟨Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp),
      (intPrimeIdeal_isPrime p hp).comap ratReflexRingEquiv.toRingHom⟩
  have hlocal (F : ReflexNumberField) (e : F = ReflexNumberField.rat) :
      (Eq.mpr (congrArg ReflexPrimeDatum e) v).localRing ≃+* IntLocalizedAt p hp := by
    subst F
    change Localization.AtPrime
      (Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)) ≃+* IntLocalizedAt p hp
    refine IsLocalization.ringEquivOfRingEquiv
      (M := (Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)).primeCompl)
      (T := intPrimeCompl p hp) _ _ ratReflexRingEquiv ?_
    rw [intPrimeCompl_eq_primeCompl]
    change ((intPrimeIdeal p hp).primeCompl.comap ratReflexRingEquiv.toMonoidHom).map
      ratReflexRingEquiv.toMonoidHom = (intPrimeIdeal p hp).primeCompl
    exact Submonoid.map_comap_eq_of_surjective ratReflexRingEquiv.surjective _
  exact hlocal _ (reflexField_eq_rat .adjoint)

def modularExtensionRingEquiv (p : ℕ) (hp : p.Prime) :
    Extension (basePrime p hp).localRing ≃+* Extension (IntLocalizedAt p hp) :=
  AdjoinRoot.mapRingEquiv (modularBasePrimeRingEquiv p hp) _ _
    (by simp [polynomial])

instance modularExtension_isDomain (p : ℕ) (hp : p.Prime) :
    IsDomain (Extension (basePrime p hp).localRing) :=
  Function.Injective.isDomain (modularExtensionRingEquiv p hp)
    (modularExtensionRingEquiv p hp).injective

theorem modular_three_unit (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    IsUnit (3 : (basePrime p hp).localRing) := by
  apply (isUnit_map_iff (modularBasePrimeRingEquiv p hp) (3 : _)).mp
  simpa only [map_ofNat] using integral_three_unit p hp h

def modularCyclotomicGaloisBase (p : ℕ) (hp : p.Prime) (h : 5 ≤ p) :
    Va3FiniteGaloisBase (basePrime p hp).localRing :=
  cyclotomicGaloisBase (basePrime p hp).localRing (modular_three_unit p hp h)

end VasiuICM.StandardModularIntegralComponentBase

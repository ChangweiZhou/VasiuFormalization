import RequestProject.Conditional.LocalizedProductFactor
import RequestProject.Conditional.LocalizationBaseRestriction
import RequestProject.Verified.LocalizationInvariant
import RequestProject.Verified.InvariantSubalgebraEquiv
import RequestProject.Conditional.TameFiniteEtaleInvariant

/-!
# Localized tame invariant descent

This module isolates localization of a single finite invariant algebra and the
one-step étale descent used in the raw completed tower.
-/

namespace VasiuICM.Conditional

open VasiuICM.Verified

noncomputable section

universe u v w

/-- Equal elements define canonically equivalent principal localizations. -/
noncomputable def localizationAwayAlgEquiv_of_eq
    {A : Type*} [CommRing A] {s t : A} (h : s = t) :
    Localization.Away s ≃ₐ[A] Localization.Away t := by
  subst t
  exact AlgEquiv.refl

@[simp] theorem localizationAwayAlgEquiv_of_eq_rfl
    {A : Type*} [CommRing A] (s : A) :
    localizationAwayAlgEquiv_of_eq (s := s) (t := s) rfl = AlgEquiv.refl := rfl

/-
The localized action induced by an actual algebra action.
-/
noncomputable def localizedAdjacentAction
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (ρ : G →* (B ≃ₐ[A] B)) (s : A) :
    letI : Algebra (Localization.Away s)
        (Localization.Away (algebraMap A B s)) :=
      (Localization.awayMap (algebraMap A B) s).toAlgebra
    G →* (Localization.Away (algebraMap A B s) ≃ₐ[Localization.Away s]
      Localization.Away (algebraMap A B s)) := by
  letI : Algebra (Localization.Away s)
      (Localization.Away (algebraMap A B s)) :=
    (Localization.awayMap (algebraMap A B) s).toAlgebra
  refine
    { toFun := fun g => localization_pi_equiv_of_algEquiv (ρ g) s
      map_one' := ?_
      map_mul' := ?_ }
  · apply AlgEquiv.ext
    intro x
    induction x using Localization.induction_on with
    | _ z =>
      rcases z with ⟨b, y⟩
      rw [Localization.mk_eq_mk', localization_pi_equiv_of_algEquiv_mk]
      simp
  · intro g h
    apply AlgEquiv.ext
    intro x
    induction x using Localization.induction_on with
    | _ z =>
      rcases z with ⟨b, y⟩
      rw [Localization.mk_eq_mk', localization_pi_equiv_of_algEquiv_mk]
      change _ = localization_pi_equiv_of_algEquiv (ρ g) s
        (localization_pi_equiv_of_algEquiv (ρ h) s
          (IsLocalization.mk' _ b y))
      rw [localization_pi_equiv_of_algEquiv_mk,
        localization_pi_equiv_of_algEquiv_mk]
      simp

/-
The localized action agrees with the original action on localization
constructors.
-/
theorem localizedAdjacentAction_mk
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (ρ : G →* (B ≃ₐ[A] B)) (s : A) (g : G)
    (x : B) (y : Submonoid.powers (algebraMap A B s)) :
    localizedAdjacentAction ρ s g
        (IsLocalization.mk' (Localization.Away (algebraMap A B s)) x y) =
      IsLocalization.mk' (Localization.Away (algebraMap A B s)) (ρ g x)
        (⟨ρ g y, by
          change ∃ n : ℕ, (algebraMap A B s) ^ n = ρ g (y : B)
          rcases y.2 with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          calc
            (algebraMap A B s) ^ n = ρ g ((algebraMap A B s) ^ n) := by
              rw [map_pow, (ρ g).commutes]
            _ = ρ g (y : B) := congrArg (ρ g) hn⟩ :
          Submonoid.powers (algebraMap A B s)) := by
  convert localization_pi_equiv_of_algEquiv_mk ( ρ g ) s x y using 1
  -- Mathlib v4.31: `convert` leaves the definitional comparison.
  all_goals try with_unfolding_all rfl

/-
The localized action agrees with the original action on algebra-map
images.
-/
theorem localizedAdjacentAction_algebraMap
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (ρ : G →* (B ≃ₐ[A] B)) (s : A) (g : G) (x : B) :
    localizedAdjacentAction ρ s g
        (algebraMap B (Localization.Away (algebraMap A B s)) x) =
      algebraMap B (Localization.Away (algebraMap A B s)) (ρ g x) := by
  exact localization_pi_equiv_of_algEquiv_algebraMap ( ρ g ) s x

/-
The localized action fixes the localized base.
-/
theorem localizedAdjacentAction_fixes_base
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] (ρ : G →* (B ≃ₐ[A] B)) (s : A) (g : G)
    (x : Localization.Away s) :
    letI : Algebra (Localization.Away s)
        (Localization.Away (algebraMap A B s)) :=
      (Localization.awayMap (algebraMap A B) s).toAlgebra
    localizedAdjacentAction ρ s g
        (algebraMap (Localization.Away s)
          (Localization.Away (algebraMap A B s)) x) =
      algebraMap (Localization.Away s)
        (Localization.Away (algebraMap A B s)) x := by
  convert ( ( localizedAdjacentAction ρ s ) g ).commutes x using 1

/-- **Localization/fixed-algebra standard input.**  This package contains only
the one-algebra assertion that localization of an invariant algebra is the
fixed algebra of the induced localized action.  It contains no tower stage,
propagation statement, selected factor, or final conclusion. -/
structure LocalizationTameInvariantPackage : Prop where
  /-- Localization preserves the invariant-ring identity. -/
  localized_isInvariant :
    ∀ {A : Type u} {B : Type v} {G : Type w}
      [CommRing A] [CommRing B] [Algebra A B]
      [Group G] [Fintype G]
      (ρ : G →* (B ≃ₐ[A] B)) (s : A),
      (letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
       Algebra.IsInvariant A B G) →
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑ρ
      letI : Algebra (Localization.Away s)
          (Localization.Away (algebraMap A B s)) :=
        (Localization.awayMap (algebraMap A B) s).toAlgebra
      letI : MulSemiringAction G (Localization.Away (algebraMap A B s)) :=
        MulSemiringAction.compHom _ (localizedAdjacentAction ρ s)
      Algebra.IsInvariant (Localization.Away s)
        (Localization.Away (algebraMap A B s)) G

/-- Localization commutes with the fixed-algebra identity for a single tame
finite action.  The conclusion is stated as `Algebra.IsInvariant`, which is the
exact identity needed by the fixed-étale theorem. -/
theorem localization_fixedSubalgebra_equiv
    (L : LocalizationTameInvariantPackage.{u, v, w})
    {A : Type u} {B : Type v} {G : Type w} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[A] B))
    (hInv : letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      Algebra.IsInvariant A B G)
    (s : A) :
    letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
    letI : SMulCommClass G A B := SMul.comp.smulCommClass ⇑ρ
    letI : Algebra (Localization.Away s)
        (Localization.Away (algebraMap A B s)) :=
      (Localization.awayMap (algebraMap A B) s).toAlgebra
    letI : MulSemiringAction G (Localization.Away (algebraMap A B s)) :=
      MulSemiringAction.compHom _ (localizedAdjacentAction ρ s)
    Algebra.IsInvariant (Localization.Away s)
      (Localization.Away (algebraMap A B s)) G := by
  exact L.localized_isInvariant (A := A) (B := B) (G := G) ρ s hInv

/-
Transport of an invariant-ring identity across an equivariant target
algebra equivalence.  This is the explicit transport step required for the
localized adjacent invariant identity in the source argument.
-/
theorem Algebra.IsInvariant.transport_target_algEquiv
    {A B B' G : Type*}
    [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B']
    [Group G] [Fintype G]
    (ρ : G →* (B ≃ₐ[A] B))
    (ρ' : G →* (B' ≃ₐ[A] B'))
    (e : B ≃ₐ[A] B')
    (he : ∀ g x, e (ρ g x) = ρ' g (e x))
    (hInv :
      letI : MulSemiringAction G B := MulSemiringAction.compHom _ ρ
      Algebra.IsInvariant A B G) :
    letI : MulSemiringAction G B' := MulSemiringAction.compHom _ ρ'
    Algebra.IsInvariant A B' G := by
  use fun y hy => by
    convert hInv.isInvariant ( e.symm y ) _;
    · constructor <;> intro h <;> rw [ ← e.injective.eq_iff ] at * <;> aesop;
    · intro g
      have h_eq : e ((ρ g) (e.symm y)) = y := by
        aesop;
      exact e.injective ( by simpa using! h_eq )

end

end VasiuICM.Conditional
namespace VasiuICM.Conditional

open VasiuICM.Verified

noncomputable section

universe uStage uGroup

/-
Localizing a finite algebra at the image of one base element preserves
module-finiteness.
-/
theorem moduleFinite_localizationAway_of_moduleFinite
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (π : R) [Module.Finite R B] :
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R B π)) :=
      (Localization.awayMap (algebraMap R B) π).toAlgebra
    Module.Finite (Localization.Away π)
      (Localization.Away (algebraMap R B π)) := by
  convert ( Module.Finite.of_isLocalization R B ( Submonoid.powers π ) ) using 1;
  all_goals try exact?;
  -- Mathlib v4.31: the search above may already close every goal.
  all_goals
    convert IsScalarTower.of_algebraMap_eq' _
    ext
    simp +decide [ awayMap_algebraMap_compat ]

variable {R : Type u} {V : Type v} [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
  [CommRing V] [Algebra R V] [IsLocalRing V]

namespace RawCompletedTwoGroupStageSystem

/-
The lower-stage and bottom-base descriptions of the localized upper stage
are canonically equivalent.
-/
noncomputable def localizedAdjacentTargetEquiv
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    Localization.Away
        (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
          (algebraMap R (T.SemilocalStage i) π)) ≃ₐ[T.SemilocalStage (i + 1)]
      Localization.Away (algebraMap R (T.SemilocalStage (i + 1)) π) := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  apply localizationAwayAlgEquiv_of_eq
  exact (T.semilocalStageMap i).commutes π

/-
The order of an adjacent quotient is a unit on the bottom principal open
when two is a unit in the base.
-/
theorem localizedAdjacentCard_isUnit
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (hi : i < T.length)
    (π : R) (hTwoR : IsUnit (2 : R)) :
    letI := T.adjacentFintype i
    IsUnit (Fintype.card (T.AdjacentQuotient i) : Localization.Away π) := by
  convert hTwoR.map ( algebraMap R ( Localization.Away π ) ) using 1;
  rw [ T.adjacentCardTwo i hi ];
  exact Eq.symm ( map_natCast _ _ )

/-
The localized upper raw stage is finite over the localized bottom base.
-/
theorem localizedUpperStage_moduleFinite
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R) :
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (Localization.Away π)
        (Localization.Away (algebraMap R (T.SemilocalStage (i + 1)) π)) :=
      (Localization.awayMap (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
    Module.Finite (Localization.Away π)
      (Localization.Away (algebraMap R (T.SemilocalStage (i + 1)) π)) := by
  convert moduleFinite_localizationAway_of_moduleFinite π using 1;
  convert T.stageDecomposition ( i + 1 ) |> fun h => h.finite

/-- Restrict every algebra automorphism in a group action along a scalar
 tower, without changing its underlying action on elements. -/
noncomputable def AlgEquiv.restrictScalarsMonoidHom
    {C A B G : Type*}
    [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra A B] [Algebra C B]
    [IsScalarTower C A B] [Group G]
    (ρ : G →* (B ≃ₐ[A] B)) : G →* (B ≃ₐ[C] B) where
  toFun g := (ρ g).restrictScalars C
  map_one' := by
    ext x
    exact congrArg (fun e => e x) (ρ.map_one)
  map_mul' g h := by
    ext x
    exact congrArg (fun e => e x) (ρ.map_mul g h)

/-- Restricting scalars in an algebra action leaves its value on every element
unchanged. -/
@[simp] theorem AlgEquiv.restrictScalarsMonoidHom_apply
    {C A B G : Type*}
    [CommRing C] [CommRing A] [CommRing B]
    [Algebra C A] [Algebra A B] [Algebra C B]
    [IsScalarTower C A B] [Group G]
    (ρ : G →* (B ≃ₐ[A] B)) (g : G) (x : B) :
    AlgEquiv.restrictScalarsMonoidHom (C := C) ρ g x = ρ g x := rfl

/-- Module-finiteness transports backwards across an algebra equivalence. -/
theorem Module.Finite.of_algEquiv
    {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (e : B ≃ₐ[A] C)
    [Module.Finite A C] : Module.Finite A B := by
  exact Module.Finite.equiv e.symm.toLinearEquiv

/-
The canonical equivalence of the two upper localizations, regarded over
 the bottom principal localization.
-/
set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
noncomputable def localizedAdjacentTargetEquivOverBottom
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    let Rπ := Localization.Away π
    let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
    let BπA := Localization.Away
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
        (algebraMap R (T.SemilocalStage i) π))
    let BπR := Localization.Away
      (algebraMap R (T.SemilocalStage (i + 1)) π)
    letI instRπAπ : Algebra Rπ Aπ :=
      (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
    letI instAπBπA : Algebra Aπ BπA :=
      (Localization.awayMap
        (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
        (algebraMap R (T.SemilocalStage i) π)).toAlgebra
    letI instRπBπA : Algebra Rπ BπA :=
      ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
    letI instRπBπR : Algebra Rπ BπR :=
      (Localization.awayMap
        (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
    BπA ≃ₐ[Rπ] BπR := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  let Rπ := Localization.Away π
  let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
  let BπA := Localization.Away
    (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
      (algebraMap R (T.SemilocalStage i) π))
  let BπR := Localization.Away
    (algebraMap R (T.SemilocalStage (i + 1)) π)
  letI instRπAπ : Algebra Rπ Aπ :=
    (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
  letI instAπBπA : Algebra Aπ BπA :=
    (Localization.awayMap
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
      (algebraMap R (T.SemilocalStage i) π)).toAlgebra
  letI instRπBπA : Algebra Rπ BπA :=
    ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
  letI instRπBπR : Algebra Rπ BπR :=
    (Localization.awayMap
      (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
  letI : IsScalarTower R Rπ Aπ :=
    IsScalarTower.of_algebraMap_eq fun r => awayMap_algebraMap_compat π r
  letI : IsScalarTower (T.SemilocalStage i) Aπ BπA :=
    IsScalarTower.of_algebraMap_eq fun a =>
      awayMap_algebraMap_compat (algebraMap R (T.SemilocalStage i) π) a
  letI : IsScalarTower R (T.SemilocalStage i) BπA := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply R (T.SemilocalStage (i + 1)) BπA]
    rw [IsScalarTower.algebraMap_apply R (T.SemilocalStage i)
      (T.SemilocalStage (i + 1))]
    rw [IsScalarTower.algebraMap_apply (T.SemilocalStage i)
      (T.SemilocalStage (i + 1)) BπA]
  letI : IsScalarTower R Aπ BπA :=
    IsScalarTower.to₁₃₄ R (T.SemilocalStage i) Aπ BπA
  letI : IsScalarTower R Rπ BπA :=
    IsScalarTower.of_algebraMap_eq fun r => by
      calc
        algebraMap R BπA r = algebraMap Aπ BπA (algebraMap R Aπ r) :=
          IsScalarTower.algebraMap_apply R Aπ BπA r
        _ = algebraMap Aπ BπA
            (algebraMap Rπ Aπ (algebraMap R Rπ r)) := by
          rw [← IsScalarTower.algebraMap_apply R Rπ Aπ]
        _ = algebraMap Rπ BπA (algebraMap R Rπ r) := rfl
  letI : IsScalarTower R (T.SemilocalStage (i + 1)) BπA :=
    IsScalarTower.to₁₃₄ R (T.SemilocalStage i)
      (T.SemilocalStage (i + 1)) BπA
  letI : IsScalarTower R Rπ BπR :=
    IsScalarTower.of_algebraMap_eq fun r => awayMap_algebraMap_compat π r
  letI : IsScalarTower R (T.SemilocalStage (i + 1)) BπR := by
    apply IsScalarTower.of_algebraMap_eq'
    ext r
    rfl
  let eB : BπA ≃ₐ[T.SemilocalStage (i + 1)] BπR :=
    T.localizedAdjacentTargetEquiv i π
  exact AlgEquiv.restrictScalarsLocalizationOfTower (π := π) eB

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The bottom-base equivalence has exactly the underlying ring equivalence of
the already constructed upper-stage equivalence, as required in the source's
bottom-base localization comparison. -/
theorem localizedAdjacentTargetEquivOverBottom_toRingEquiv
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    let Rπ := Localization.Away π
    let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
    let BπA := Localization.Away
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
        (algebraMap R (T.SemilocalStage i) π))
    let BπR := Localization.Away
      (algebraMap R (T.SemilocalStage (i + 1)) π)
    letI : Algebra Rπ Aπ :=
      (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
    letI : Algebra Aπ BπA :=
      (Localization.awayMap
        (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
        (algebraMap R (T.SemilocalStage i) π)).toAlgebra
    letI : Algebra Rπ BπA :=
      ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
    letI : Algebra Rπ BπR :=
      (Localization.awayMap
        (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
    (T.localizedAdjacentTargetEquivOverBottom i π : BπA ≃ₐ[Rπ] BπR).toRingEquiv =
      (T.localizedAdjacentTargetEquiv i π).toRingEquiv := by
  rfl

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The bottom-base equivalence commutes with the localized bottom algebra
map, which is the map formula requested in the source. -/
theorem localizedAdjacentTargetEquivOverBottom_algebraMap
    (T : RawCompletedTwoGroupStageSystem R V) (i : ℕ) (π : R)
    (x : Localization.Away π) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    letI := T.stageCommRing (i + 1)
    letI := T.stageAlgebra (i + 1)
    letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
      (T.semilocalStageMap i).toRingHom.toAlgebra
    let Rπ := Localization.Away π
    let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
    let BπA := Localization.Away
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
        (algebraMap R (T.SemilocalStage i) π))
    let BπR := Localization.Away
      (algebraMap R (T.SemilocalStage (i + 1)) π)
    letI instRπAπ : Algebra Rπ Aπ :=
      (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
    letI instAπBπA : Algebra Aπ BπA :=
      (Localization.awayMap
        (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
        (algebraMap R (T.SemilocalStage i) π)).toAlgebra
    letI instRπBπA : Algebra Rπ BπA :=
      ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
    letI instRπBπR : Algebra Rπ BπR :=
      (Localization.awayMap
        (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
    (T.localizedAdjacentTargetEquivOverBottom i π : BπA ≃ₐ[Rπ] BπR)
        (algebraMap Rπ BπA x) = algebraMap Rπ BπR x := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  let Rπ := Localization.Away π
  let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
  let BπA := Localization.Away
    (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
      (algebraMap R (T.SemilocalStage i) π))
  let BπR := Localization.Away
    (algebraMap R (T.SemilocalStage (i + 1)) π)
  letI : Algebra Rπ Aπ :=
    (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
  letI : Algebra Aπ BπA :=
    (Localization.awayMap
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
      (algebraMap R (T.SemilocalStage i) π)).toAlgebra
  letI : Algebra Rπ BπA :=
    ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
  letI : Algebra Rπ BπR :=
    (Localization.awayMap
      (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
  exact (T.localizedAdjacentTargetEquivOverBottom i π).commutes x

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Étaleness away from the uniformizer descends through one actual adjacent
invariant stage.  The invariant calculation is performed on the canonical
localization over the lower stage; the equivalent bottom localization is used
only to transport étaleness and module-finiteness. -/
theorem etaleAway_descends_one_adjacentStage
    (T : RawCompletedTwoGroupStageSystem.{_, _, uGroup, uStage} R V) (i : ℕ) (hi : i < T.length)
    (π : R) (hTwoR : IsUnit (2 : R))
    (L : LocalizationTameInvariantPackage.{uStage, uStage, uGroup})
    (F : TameFiniteEtaleInvariantPackage.{u, uStage, uGroup})
    (hUpper :
      letI := T.stageCommRing (i + 1)
      letI := T.stageAlgebra (i + 1)
      EtaleAwayFromUniformizer R (T.SemilocalStage (i + 1)) π) :
    letI := T.stageCommRing i
    letI := T.stageAlgebra i
    EtaleAwayFromUniformizer R (T.SemilocalStage i) π := by
  letI := T.stageCommRing i
  letI := T.stageAlgebra i
  letI := T.stageCommRing (i + 1)
  letI := T.stageAlgebra (i + 1)
  letI : Algebra (T.SemilocalStage i) (T.SemilocalStage (i + 1)) :=
    (T.semilocalStageMap i).toRingHom.toAlgebra
  letI := T.adjacentGroup i
  letI := T.adjacentFintype i
  let Rπ := Localization.Away π
  let Aπ := Localization.Away (algebraMap R (T.SemilocalStage i) π)
  let BπA := Localization.Away
    (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1))
      (algebraMap R (T.SemilocalStage i) π))
  let BπR := Localization.Away
    (algebraMap R (T.SemilocalStage (i + 1)) π)
  let G := T.AdjacentQuotient i
  letI instRπAπ : Algebra Rπ Aπ :=
    (Localization.awayMap (algebraMap R (T.SemilocalStage i)) π).toAlgebra
  letI instAπBπA : Algebra Aπ BπA :=
    (Localization.awayMap
      (algebraMap (T.SemilocalStage i) (T.SemilocalStage (i + 1)))
      (algebraMap R (T.SemilocalStage i) π)).toAlgebra
  letI instRπBπA : Algebra Rπ BπA :=
    ((algebraMap Aπ BπA).comp (algebraMap Rπ Aπ)).toAlgebra
  letI instRπBπR : Algebra Rπ BπR :=
    (Localization.awayMap
      (algebraMap R (T.SemilocalStage (i + 1))) π).toAlgebra
  letI : IsScalarTower (T.SemilocalStage i) Aπ BπA :=
    IsScalarTower.of_algebraMap_eq fun a =>
      awayMap_algebraMap_compat (algebraMap R (T.SemilocalStage i) π) a
  letI : IsScalarTower R (T.SemilocalStage i) BπA := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    rw [IsScalarTower.algebraMap_apply R (T.SemilocalStage (i + 1)) BπA]
    rw [IsScalarTower.algebraMap_apply R (T.SemilocalStage i)
      (T.SemilocalStage (i + 1))]
    rw [IsScalarTower.algebraMap_apply (T.SemilocalStage i)
      (T.SemilocalStage (i + 1)) BπA]
  letI : IsScalarTower R Aπ BπA :=
    IsScalarTower.to₁₃₄ R (T.SemilocalStage i) Aπ BπA
  letI : IsScalarTower R Rπ Aπ :=
    IsScalarTower.of_algebraMap_eq fun r => awayMap_algebraMap_compat π r
  letI : IsScalarTower R Rπ BπA :=
    IsScalarTower.of_algebraMap_eq fun r => by
      calc
        algebraMap R BπA r = algebraMap Aπ BπA (algebraMap R Aπ r) :=
          IsScalarTower.algebraMap_apply R Aπ BπA r
        _ = algebraMap Aπ BπA
            (algebraMap Rπ Aπ (algebraMap R Rπ r)) := by
          rw [← IsScalarTower.algebraMap_apply R Rπ Aπ]
        _ = algebraMap Rπ BπA (algebraMap R Rπ r) := rfl
  letI : IsScalarTower Rπ Aπ BπA :=
    IsScalarTower.of_algebraMap_eq' rfl
  let ρ : G →* (T.SemilocalStage (i + 1) ≃ₐ[T.SemilocalStage i]
      T.SemilocalStage (i + 1)) := T.adjacentAction i hi
  let ρA : G →* (BπA ≃ₐ[Aπ] BπA) :=
    localizedAdjacentAction ρ (algebraMap R (T.SemilocalStage i) π)
  letI : MulSemiringAction G (T.SemilocalStage (i + 1)) :=
    MulSemiringAction.compHom _ ρ
  letI : SMulCommClass G (T.SemilocalStage i)
      (T.SemilocalStage (i + 1)) := SMul.comp.smulCommClass ⇑ρ
  letI : MulSemiringAction G BπA := MulSemiringAction.compHom _ ρA
  have hInvA : Algebra.IsInvariant Aπ BπA G := by
    exact L.localized_isInvariant
      (A := T.SemilocalStage i) (B := T.SemilocalStage (i + 1)) (G := G)
      ρ (algebraMap R (T.SemilocalStage i) π) (T.adjacentInvariant i hi)
  have hInjectiveA : Function.Injective (algebraMap Aπ BπA) := by
    apply IsLocalization.map_injective_of_injective
      (Submonoid.powers (algebraMap R (T.SemilocalStage i) π)) Aπ BπA
    exact T.adjacentMapInjective i hi
  let ρR : G →* (BπA ≃ₐ[Rπ] BπA) :=
    AlgEquiv.restrictScalarsMonoidHom (C := Rπ) ρA
  let hInvR : @Algebra.IsInvariant Aπ BπA G _ _ instAπBπA _
      (MulSemiringAction.compHom _ ρR) := by
    refine ⟨?_⟩
    intro x hx
    apply hInvA.isInvariant x
    intro g
    exact hx g
  letI : MulSemiringAction G BπA := MulSemiringAction.compHom _ ρR
  letI : SMulCommClass G Rπ BπA := SMul.comp.smulCommClass ⇑ρR
  let eFixed : Aπ ≃ₐ[Rπ] FixedPoints.subalgebra Rπ BπA G := by
    let f : Aπ →ₐ[Rπ] FixedPoints.subalgebra Rπ BπA G :=
      AlgHom.codRestrict (IsScalarTower.toAlgHom Rπ Aπ BπA)
        (FixedPoints.subalgebra Rπ BπA G) (by
          intro a g
          exact (ρA g).commutes a)
    apply AlgEquiv.ofBijective f
    constructor
    · intro a b hab
      apply hInjectiveA
      exact congrArg Subtype.val hab
    · intro b
      rcases hInvR.isInvariant b.1 b.2 with ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
  let eTarget : BπA ≃ₐ[Rπ] BπR :=
    T.localizedAdjacentTargetEquivOverBottom i π
  have hEtaleR : Algebra.Etale Rπ BπR := hUpper
  haveI hEtaleA : Algebra.Etale Rπ BπA :=
    Algebra.Etale.of_equiv eTarget.symm
  haveI hFiniteR : Module.Finite Rπ BπR :=
    T.localizedUpperStage_moduleFinite i π
  haveI hFiniteA : Module.Finite Rπ BπA :=
    Module.Finite.of_algEquiv eTarget
  have hFixedEtale : Algebra.Etale Rπ (FixedPoints.subalgebra Rπ BπA G) :=
    F.fixed_etale (A := Rπ) (B := BπA) (G := G) ρR
      hFiniteA hEtaleA (T.localizedAdjacentCard_isUnit i hi π hTwoR)
  letI := hFixedEtale
  exact Algebra.Etale.of_equiv eFixed.symm

end RawCompletedTwoGroupStageSystem

end

end VasiuICM.Conditional
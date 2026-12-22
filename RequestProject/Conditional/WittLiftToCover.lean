import RequestProject.Conditional.CompletedBranchComparison
import RequestProject.Conditional.CompletedRawTerminalComparison
import RequestProject.Open.GSTOrdinaryDensity
import RequestProject.Verified.GaloisPropagation

/-!
# Genuine Witt-lift to completed-cover interface

This module constructs the closed prime and localization map determined by a
Witt-valued point, then packages the actual completed local base and raw tower
needed to consume the completed two-group theorem.  No Kummer presentation,
generic root, parity statement, quadratic generic fibre, first bad stage, or
étaleness conclusion is stored.
-/

namespace VasiuICM

noncomputable section

namespace Open.WittLiftPointData

/-- **Closed reduction prime of a Witt-valued point (the closed point in the
DVR).**  This is the contraction of the principal uniformizer ideal. -/
noncomputable def closedPrime
    {V A : Type*} [CommRing V] [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) : Ideal A :=
  (Ideal.span {π}).comap z.mapToDVR.toRingHom

/-- **The closed reduction ideal is prime for a DVR uniformizer.** -/
theorem closedPrime_isPrime
    {V A : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) (hπ : Irreducible π) :
    (z.closedPrime π).IsPrime := by
  haveI : (Ideal.span {π}).IsPrime :=
    (Ideal.span_singleton_prime hπ.ne_zero).mpr (irreducible_iff_prime.mp hπ)
  exact Ideal.IsPrime.comap z.mapToDVR.toRingHom

/-- **The base uniformizer belongs to the closed reduction prime.** -/
theorem algebraMap_uniformizer_mem_closedPrime
    {V A : Type*} [CommRing V] [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) :
    algebraMap V A π ∈ z.closedPrime π := by
  change z.mapToDVR (algebraMap V A π) ∈ Ideal.span {π}
  simpa using! Ideal.mem_span_singleton_self π

/-- **Localization map attached canonically to the Witt point.**  Every
complement denominator maps outside the DVR maximal ideal and hence to a unit. -/
noncomputable def localMapToDVR
    {V A : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) (hπ : Irreducible π) :
    letI := z.closedPrime_isPrime π hπ
    Localization.AtPrime (z.closedPrime π) →ₐ[V] V := by
  letI := z.closedPrime_isPrime π hπ
  apply @IsLocalization.liftAlgHom V _ A _ _ (z.closedPrime π).primeCompl
    (Localization.AtPrime (z.closedPrime π)) _ _ _ _ V _ _ _ z.mapToDVR
  intro y
  by_contra hu
  have hm : z.mapToDVR y.1 ∈ nonunits V := mem_nonunits_iff.mpr hu
  rw [← IsLocalRing.mem_maximalIdeal, hπ.maximalIdeal_eq] at hm
  exact y.2 hm

/-- **The localized Witt map extends the original Witt-valued point.** -/
@[simp] theorem localMapToDVR_comp_localization
    {V A : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) (hπ : Irreducible π) (a : A) :
    letI := z.closedPrime_isPrime π hπ
    z.localMapToDVR π hπ (algebraMap A (Localization.AtPrime (z.closedPrime π)) a) =
      z.mapToDVR a := by
  letI := z.closedPrime_isPrime π hπ
  change IsLocalization.lift _ (algebraMap A (Localization.AtPrime (z.closedPrime π)) a) = _
  simpa using! IsLocalization.lift_mk' (M := (z.closedPrime π).primeCompl)
    (S := Localization.AtPrime (z.closedPrime π)) a 1

/-- **The localized Witt map is a `V`-algebra map.** -/
@[simp] theorem localMapToDVR_algebraMap
    {V A : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) (hπ : Irreducible π) (v : V) :
    letI := z.closedPrime_isPrime π hπ
    z.localMapToDVR π hπ
      (algebraMap V (Localization.AtPrime (z.closedPrime π)) v) = v := by
  letI := z.closedPrime_isPrime π hπ
  exact (z.localMapToDVR π hπ).commutes v

/-- **The local ring at the closed reduction prime, with its prime instance
canonically derived from the uniformizer.** -/
abbrev closedLocalRing
    {V A : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [Algebra V A]
    (z : Open.WittLiftPointData V A) (π : V) (hπ : Irreducible π) :=
  letI := z.closedPrime_isPrime π hπ
  Localization.AtPrime (z.closedPrime π)

end Open.WittLiftPointData

namespace CoverWittLiftPointData

/-- **An actual lift of the source Witt-valued point to the finite cover.**
The primitive datum is the cover map to the DVR; its restriction to the base is
the original Witt point. -/
structure Data
    (V A B : Type*) [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    (z : Open.WittLiftPointData V A) where
  /-- The actual cover-valued Witt point. -/
  mapToCoverDVR : B →ₐ[V] V
  /-- Its restriction to the base is the given Witt-valued point. -/
  restricts : mapToCoverDVR.comp (IsScalarTower.toAlgHom V A B) = z.mapToDVR

end CoverWittLiftPointData

abbrev CoverWittLiftPointData := CoverWittLiftPointData.Data

namespace CoverWittLiftPointData

/-- **The branch selected by an actual cover lift:** the contraction of the
closed point of the DVR. -/
noncomputable def chosenPrime
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {z : Open.WittLiftPointData V A} (w : CoverWittLiftPointData V A B z)
    (π : V) : Ideal B :=
  (Ideal.span {π}).comap w.mapToCoverDVR.toRingHom

/-- **The base uniformizer belongs to the branch selected by the cover lift.** -/
theorem algebraMap_uniformizer_mem_chosenPrime
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {z : Open.WittLiftPointData V A} (w : CoverWittLiftPointData V A B z)
    (π : V) : algebraMap V B π ∈ w.chosenPrime π := by
  change w.mapToCoverDVR (algebraMap V B π) ∈ Ideal.span {π}
  simpa using! Ideal.mem_span_singleton_self π

/-- **The branch selected by a cover lift is prime.** -/
theorem chosenPrime_isPrime
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) :
    (w.chosenPrime π).IsPrime := by
  haveI : (Ideal.span {π}).IsPrime :=
    (Ideal.span_singleton_prime hπ.ne_zero).mpr (irreducible_iff_prime.mp hπ)
  exact Ideal.IsPrime.comap w.mapToCoverDVR.toRingHom

/-- **The selected cover branch lies over the Witt reduction prime.** -/
theorem liesOver
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {z : Open.WittLiftPointData V A} (w : CoverWittLiftPointData V A B z)
    (π : V) :
    (w.chosenPrime π).comap (algebraMap A B) = z.closedPrime π := by
  ext a
  change w.mapToCoverDVR (algebraMap A B a) ∈ Ideal.span {π} ↔
    z.mapToDVR a ∈ Ideal.span {π}
  rw [← DFunLike.congr_fun w.restricts a]
  rfl

/-- **The local section of the selected cover branch induced by its DVR point.** -/
noncomputable def localMapToDVR
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) :
    letI := w.chosenPrime_isPrime π hπ
    Localization.AtPrime (w.chosenPrime π) →ₐ[V] V := by
  letI := w.chosenPrime_isPrime π hπ
  apply @IsLocalization.liftAlgHom V _ B _ _ (w.chosenPrime π).primeCompl
    (Localization.AtPrime (w.chosenPrime π)) _ _ _ _ V _ _ _ w.mapToCoverDVR
  intro y
  by_contra hu
  have hm : w.mapToCoverDVR y.1 ∈ nonunits V := mem_nonunits_iff.mpr hu
  rw [← IsLocalRing.mem_maximalIdeal, hπ.maximalIdeal_eq] at hm
  exact y.2 hm

/-- **The derived local section extends the actual cover lift.** -/
@[simp] theorem localMapToDVR_comp_localization
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) (b : B) :
    letI := w.chosenPrime_isPrime π hπ
    w.localMapToDVR π hπ (algebraMap B (Localization.AtPrime (w.chosenPrime π)) b) =
      w.mapToCoverDVR b := by
  letI := w.chosenPrime_isPrime π hπ
  change IsLocalization.lift _ (algebraMap B (Localization.AtPrime (w.chosenPrime π)) b) = _
  simpa using! IsLocalization.lift_mk' (M := (w.chosenPrime π).primeCompl)
    (S := Localization.AtPrime (w.chosenPrime π)) b 1

/-- **The derived cover-local section restricts to the original Witt point.** -/
theorem localMapToDVR_restricts_to_base
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) (a : A) :
    letI := w.chosenPrime_isPrime π hπ
    w.localMapToDVR π hπ
      (algebraMap B (Localization.AtPrime (w.chosenPrime π)) (algebraMap A B a)) =
      z.mapToDVR a := by
  letI := w.chosenPrime_isPrime π hπ
  rw [w.localMapToDVR_comp_localization]
  exact DFunLike.congr_fun w.restricts a

/-- **The canonical base prime of the tower** (Prompt 1, §1): the contraction of
the selected cover branch `w.chosenPrime π` to the base `A`.  This is the actual
base prime used by the canonical completed tower.  It equals `z.closedPrime π`
(`basePrime_eq_closedPrime`) but is constructed *directly* from the cover lift, so
that all canonical stage sections can be built over the same carrier without
`HEq` transport. -/
noncomputable def basePrime
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {z : Open.WittLiftPointData V A} (w : CoverWittLiftPointData V A B z)
    (π : V) : Ideal A :=
  (w.chosenPrime π).comap (algebraMap A B)

/-- **The canonical base prime is prime** (Prompt 1, §1). -/
theorem basePrime_isPrime
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) :
    (w.basePrime π).IsPrime := by
  letI := w.chosenPrime_isPrime π hπ
  exact Ideal.IsPrime.comap (algebraMap A B)

/-- **The canonical base prime equals the Witt reduction prime** (Prompt 1, §1).
This is exactly `w.liesOver π`, exposed under the canonical name. -/
theorem basePrime_eq_closedPrime
    {V A B : Type*} [CommRing V] [CommRing A] [CommRing B]
    [Algebra V A] [Algebra V B] [Algebra A B] [IsScalarTower V A B]
    {z : Open.WittLiftPointData V A} (w : CoverWittLiftPointData V A B z)
    (π : V) :
    w.basePrime π = z.closedPrime π :=
  w.liesOver π

/-- **The localized base section over the canonical branch prime** (Prompt 1, §2):
`A_p → V` with `p = w.basePrime π`, built *directly* from `z.mapToDVR : A →ₐ[V] V`
by the localization universal property.  A denominator `a ∉ w.basePrime π` maps to
a unit in `V`: if `z.mapToDVR a` were a nonunit it would lie in the maximal ideal
`(π)`, forcing `a ∈ z.closedPrime π = w.basePrime π`, a contradiction.  This does
**not** transport `z.localMapToDVR`. -/
noncomputable def baseLocalMapToDVR
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) :
    letI := w.basePrime_isPrime π hπ
    Localization.AtPrime (w.basePrime π) →ₐ[V] V := by
  letI := w.basePrime_isPrime π hπ
  apply @IsLocalization.liftAlgHom V _ A _ _ (w.basePrime π).primeCompl
    (Localization.AtPrime (w.basePrime π)) _ _ _ _ V _ _ _ z.mapToDVR
  intro y
  by_contra hu
  have hm : z.mapToDVR y.1 ∈ nonunits V := mem_nonunits_iff.mpr hu
  rw [← IsLocalRing.mem_maximalIdeal, hπ.maximalIdeal_eq] at hm
  have hmem : y.1 ∈ z.closedPrime π := hm
  rw [← w.basePrime_eq_closedPrime π] at hmem
  exact y.2 hmem

/-- **The localized base section extends the Witt point** (Prompt 1, §3). -/
@[simp] theorem baseLocalMapToDVR_comp_localization
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) (a : A) :
    letI := w.basePrime_isPrime π hπ
    w.baseLocalMapToDVR π hπ
        (algebraMap A (Localization.AtPrime (w.basePrime π)) a) =
      z.mapToDVR a := by
  letI := w.basePrime_isPrime π hπ
  change IsLocalization.lift _ (algebraMap A (Localization.AtPrime (w.basePrime π)) a) = _
  simpa using! IsLocalization.lift_mk' (M := (w.basePrime π).primeCompl)
    (S := Localization.AtPrime (w.basePrime π)) a 1

/-- **The localized base section restricts to the Witt point** (Prompt 1, §3).
Stated in the form requested by the prompt; identical to
`baseLocalMapToDVR_comp_localization`. -/
theorem baseLocalMapToDVR_restricts
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) (a : A) :
    letI := w.basePrime_isPrime π hπ
    w.baseLocalMapToDVR π hπ
        (algebraMap A (Localization.AtPrime (w.basePrime π)) a) =
      z.mapToDVR a :=
  w.baseLocalMapToDVR_comp_localization π hπ a

/-- **General `HEq` invariance of a localization lift under ideal equality.**
Helper for `baseLocalMapToDVR_eq_wittTransport`: two `IsLocalization.liftAlgHom`
of the same `V`-algebra map `f : A →ₐ[V] V` at propositionally-equal primes
`p = q` are heterogeneously equal (the two constructions differ only in
proof-irrelevant data). -/
theorem liftAlgHom_heq_of_ideal_eq
    {V A : Type*} [CommRing V] [CommRing A] [Algebra V A]
    (f : A →ₐ[V] V) {p q : Ideal A} (hp : p.IsPrime) (hq : q.IsPrime)
    (hunits_p : ∀ y : (letI := hp; p.primeCompl), IsUnit (f y.1))
    (hunits_q : ∀ y : (letI := hq; q.primeCompl), IsUnit (f y.1))
    (h : p = q) :
    letI := hp; letI := hq
    HEq (@IsLocalization.liftAlgHom V _ A _ _ (letI := hp; p.primeCompl)
          (Localization.AtPrime p) _ _ _ _ V _ _ _ f hunits_p)
        (@IsLocalization.liftAlgHom V _ A _ _ (letI := hq; q.primeCompl)
          (Localization.AtPrime q) _ _ _ _ V _ _ _ f hunits_q) := by
  subst h
  congr

/-- **Audit comparison with the Witt-localized map** (Prompt 1, §3).  The
directly-constructed branch-base section agrees, after transporting along
`basePrime_eq_closedPrime`, with the earlier Witt-localized section
`z.localMapToDVR`.  This is an audit theorem only: downstream canonical
constructions use `baseLocalMapToDVR` directly. -/
theorem baseLocalMapToDVR_eq_wittTransport
    {V A B : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing A] [CommRing B] [Algebra V A] [Algebra V B] [Algebra A B]
    [IsScalarTower V A B] {z : Open.WittLiftPointData V A}
    (w : CoverWittLiftPointData V A B z) (π : V) (hπ : Irreducible π) :
    letI := w.basePrime_isPrime π hπ
    letI := z.closedPrime_isPrime π hπ
    HEq (w.baseLocalMapToDVR π hπ) (z.localMapToDVR π hπ) :=
  liftAlgHom_heq_of_ideal_eq z.mapToDVR (w.basePrime_isPrime π hπ)
    (z.closedPrime_isPrime π hπ) _ _ (w.basePrime_eq_closedPrime π)

end CoverWittLiftPointData

end

end VasiuICM

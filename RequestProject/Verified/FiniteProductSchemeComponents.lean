import RequestProject.Verified.ProductSchemeConnectedComponents

/-!
# Connected components of the spectrum of a finite product, and geometric connectedness

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*): the selected component of
  the relevant fibre must stay connected after every extension of the base
  field, and *every* component has to be handled.

`RequestProject/Verified/ProductSchemeConnectedComponents.lean` proves the
componentwise statement for a base whose coordinate ring is a product of *two*
factors — the case of the fine level-three modular base of this repository.  A
Shimura variety over its reflex field generally splits into more than two
geometric components, so this module proves the same statements for a product
indexed by an arbitrary finite type.

Main results.

* `VasiuICM.isClopen_range_comap_eval` — the piece of `Spec (Π i, R i)` cut out
  by the `i`-th factor is open and closed;
* `VasiuICM.connectedComponent_eq_range_comap_eval` — when every factor has
  preconnected spectrum, these pieces are exactly the connected components;
* `VasiuICM.geometrically_connectedSpace_component_of_pi` — every connected
  component of `Spec (Π i, R i)` is geometrically connected over the base field
  provided every factor is;
* `VasiuICM.geometrically_connectedSpace_component_of_algEquiv_pi` — the same for
  an algebra merely isomorphic to such a finite product.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace VasiuICM

section PiSpectrum

variable {ι : Type u} [Fintype ι] [DecidableEq ι] (R : ι → Type u) [∀ i, CommRing (R i)]

/-- The `i`-th orthogonal idempotent of a finite product of rings. -/
def piIdem (i : ι) : (∀ j, R j) := Pi.single i 1

omit [Fintype ι] in
theorem piIdem_apply_self (i : ι) : piIdem R i i = 1 := by
  simp [piIdem]

omit [Fintype ι] in
theorem piIdem_apply_of_ne {i j : ι} (h : j ≠ i) : piIdem R i j = 0 := by
  simp [piIdem, Pi.single_eq_of_ne h]

theorem sum_piIdem : (∑ i, piIdem R i) = 1 := by
  funext j
  classical
  simp [piIdem]

omit [Fintype ι] in
theorem evalRingHom_surjective (i : ι) : Function.Surjective (Pi.evalRingHom R i) := by
  intro a
  exact ⟨Function.update 0 i a, by simp⟩

omit [Fintype ι] [DecidableEq ι] in
theorem mem_ker_evalRingHom_iff (i : ι) (x : ∀ j, R j) :
    x ∈ RingHom.ker (Pi.evalRingHom R i) ↔ x i = 0 := Iff.rfl

omit [Fintype ι] in
theorem range_comap_eval (i : ι) :
    Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i))
      = PrimeSpectrum.zeroLocus (RingHom.ker (Pi.evalRingHom R i) : Set (∀ j, R j)) :=
  range_comap_of_surjective _ _ (evalRingHom_surjective R i)

omit [Fintype ι] in
theorem isClosed_range_comap_eval (i : ι) :
    IsClosed (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i))) := by
  rw [range_comap_eval]
  exact PrimeSpectrum.isClosed_zeroLocus _

/-- **Every prime of a finite product of rings comes from exactly one factor
(existence).**

Informal source: the decomposition of a split base into its components (§8.1 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem exists_mem_range_comap_eval (p : PrimeSpectrum (∀ j, R j)) :
    ∃ i, p ∈ Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i)) := by
  classical
  -- some idempotent is not in `p`, since they sum to `1`
  have hone : ∃ i, piIdem R i ∉ p.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have : (1 : ∀ j, R j) ∈ p.asIdeal := by
      rw [← sum_piIdem R]
      exact Ideal.sum_mem _ fun i _ => hcon i
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)
  obtain ⟨i, hi⟩ := hone
  refine ⟨i, ?_⟩
  rw [range_comap_eval]
  intro x hx
  have hx0 : x i = 0 := hx
  have hzero : x * piIdem R i = 0 := by
    funext j
    by_cases h : j = i
    · subst h
      simp [piIdem_apply_self, hx0]
    · simp [piIdem_apply_of_ne R h]
  have hmem : x * piIdem R i ∈ p.asIdeal := by rw [hzero]; exact p.asIdeal.zero_mem
  exact (p.isPrime.mem_or_mem hmem).resolve_right hi

/-- **Every prime of a finite product of rings comes from exactly one factor
(uniqueness).** -/
theorem disjoint_range_comap_eval {i j : ι} (h : i ≠ j) :
    Disjoint (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i)))
      (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R j))) := by
  classical
  rw [Set.disjoint_left]
  intro p hpi hpj
  rw [range_comap_eval] at hpi hpj
  have hall : ∀ k, piIdem R k ∈ p.asIdeal := by
    intro k
    by_cases hk : k = i
    · subst hk
      refine hpj ?_
      show piIdem R k j = 0
      exact piIdem_apply_of_ne R (Ne.symm h)
    · refine hpi ?_
      show piIdem R k i = 0
      exact piIdem_apply_of_ne R (fun hik : i = k => hk hik.symm)
  have : (1 : ∀ j, R j) ∈ p.asIdeal := by
    rw [← sum_piIdem R]
    exact Ideal.sum_mem _ fun k _ => hall k
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

/-- **The piece of the spectrum cut out by one factor is open and closed.**

Informal source: "the base splits into its components" (§8.1 of
`Vasiu_integral_models_streamlined.tex`; Va3 6.2.3). -/
theorem isClopen_range_comap_eval (i : ι) :
    IsClopen (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i))) := by
  classical
  refine ⟨isClosed_range_comap_eval R i, ?_⟩
  have hcompl : (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i)))ᶜ
      = ⋃ j ∈ (Finset.univ.erase i), Set.range (PrimeSpectrum.comap (Pi.evalRingHom R j)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, hj⟩ := exists_mem_range_comap_eval R p
      have hji : j ≠ i := by
        rintro rfl
        exact hp hj
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
    · intro hp hpi
      obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.mp hp
      exact Set.disjoint_left.mp
        (disjoint_range_comap_eval R (Ne.symm (Finset.mem_erase.mp hj).1)) hpi hmem
  rw [← isClosed_compl_iff, hcompl]
  exact Set.Finite.isClosed_biUnion (Finset.univ.erase i).finite_toSet
    fun j _ => isClosed_range_comap_eval R j

omit [Fintype ι] [DecidableEq ι] in
/-- **The piece cut out by one factor is preconnected when that factor has
preconnected spectrum.** -/
theorem isPreconnected_range_comap_eval (i : ι) (hR : PreconnectedSpace (PrimeSpectrum (R i))) :
    _root_.IsPreconnected (Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i))) := by
  have := hR
  simpa using!
    (isPreconnected_univ (α := PrimeSpectrum (R i))).image
      (PrimeSpectrum.comap (Pi.evalRingHom R i))
      (PrimeSpectrum.continuous_comap _).continuousOn

/-- **The connected components of the spectrum of a finite product of rings with
preconnected spectra are exactly the pieces cut out by the factors.**

Informal source: the identification of the connected components of a split base
with its factors, used in §8.1 of `Vasiu_integral_models_streamlined.tex` and in
Va3 6.2.3. -/
theorem connectedComponent_eq_range_comap_eval (i : ι)
    (hR : PreconnectedSpace (PrimeSpectrum (R i))) {p : PrimeSpectrum (∀ j, R j)}
    (hp : p ∈ Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i))) :
    connectedComponent p = Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i)) :=
  connectedComponent_eq_of_isClopen_of_isPreconnected (isClopen_range_comap_eval R i)
    (isPreconnected_range_comap_eval R i hR) hp

end PiSpectrum

section PiScheme

variable (K : Type u) [Field K] {ι : Type u} [Fintype ι] [DecidableEq ι]
  (R : ι → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]

/-- The `i`-th factor of a finite product of algebras, as a morphism of affine
schemes. -/
def specEval (i : ι) : Spec (CommRingCat.of (R i)) ⟶ Spec (CommRingCat.of (∀ j, R j)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom R i))

instance (i : ι) : IsOpenImmersion (specEval R i) := by
  letI := (Pi.evalRingHom R i).toAlgebra
  have hidem : IsIdempotentElem (piIdem R i) := by
    funext j
    by_cases h : j = i
    · subst h; simp [piIdem]
    · simp [piIdem, Pi.single_eq_of_ne h]
  have hmul : ∀ x y : (∀ j, R j),
      algebraMap (∀ j, R j) (R i) x = algebraMap (∀ j, R j) (R i) y ↔
        piIdem R i * x = piIdem R i * y := by
    intro x y
    constructor
    · intro h
      funext j
      show piIdem R i j * x j = piIdem R i j * y j
      by_cases hj : j = i
      · subst hj
        rw [piIdem_apply_self, one_mul, one_mul]
        exact h
      · rw [piIdem_apply_of_ne R hj, zero_mul, zero_mul]
    · intro h
      have h2 : piIdem R i i * x i = piIdem R i i * y i := congrFun h i
      rw [piIdem_apply_self, one_mul, one_mul] at h2
      exact h2
  haveI : IsLocalization.Away (piIdem R i) (R i) :=
    IsLocalization.away_of_isIdempotentElem_of_mul hidem hmul (evalRingHom_surjective R i)
  exact IsOpenImmersion.of_isLocalization (piIdem R i)

omit [Fintype ι] [DecidableEq ι] in
theorem range_specEval (i : ι) :
    Set.range (specEval R i).base = Set.range (PrimeSpectrum.comap (Pi.evalRingHom R i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Each factor projection is a morphism over the base field. -/
theorem specEval_comp_structMap (i : ι) :
    specEval R i ≫ Spec.map (CommRingCat.ofHom (algebraMap K (∀ j, R j)))
      = Spec.map (CommRingCat.ofHom (algebraMap K (R i))) := by
  rw [specEval, ← Spec.map_comp]
  rfl

/-- **Every connected component of `Spec (Π i, R i)` is geometrically connected
over the base field, provided every factor is.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), for a
base that has split into an arbitrary finite number of pieces. -/
theorem geometrically_connectedSpace_component_of_pi
    (hRc : ∀ i, PreconnectedSpace (PrimeSpectrum (R i)))
    (hR : ∀ i, geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K (R i)))))
    {W : Scheme.{u}} (incl : W ⟶ Spec (CommRingCat.of (∀ j, R j))) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (∀ j, R j)))) := by
  obtain ⟨i, hmem⟩ := exists_mem_range_comap_eval R (incl.base pt)
  have hr : Set.range incl.base = Set.range (specEval R i).base := by
    rw [hrange, range_specEval, connectedComponent_eq_range_comap_eval R i (hRc i) hmem]
  have hfac : (IsOpenImmersion.isoOfRangeEq incl (specEval R i) hr).hom ≫
      (specEval R i ≫ Spec.map (CommRingCat.ofHom (algebraMap K (∀ j, R j))))
      = incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (∀ j, R j))) := by
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
  refine geometrically_connectedSpace_of_iso_over_base _ hfac ?_
  rw [specEval_comp_structMap]
  exact hR i

variable (A : Type u) [CommRing A] [Algebra K A]

/-- **Every connected component of `Spec A` is geometrically connected over the
base field, when `A` is isomorphic to a finite product of geometrically
connected factors.**

Informal source: same as `geometrically_connectedSpace_component_of_pi`; this is
the form in which a split base presented only up to isomorphism can be used. -/
theorem geometrically_connectedSpace_component_of_algEquiv_pi
    (e : A ≃ₐ[K] ∀ j, R j)
    (hRc : ∀ i, PreconnectedSpace (PrimeSpectrum (R i)))
    (hR : ∀ i, geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K (R i)))))
    {W : Scheme.{u}} (incl : W ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  set f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (∀ j, R j)) :=
    Spec.map (CommRingCat.ofHom e.symm.toAlgHom.toRingHom) with hf
  haveI : IsIso f := by
    refine ⟨Spec.map (CommRingCat.ofHom e.toAlgHom.toRingHom), ?_, ?_⟩
    · rw [hf, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => e.symm_apply_apply x)
    · rw [hf, ← Spec.map_comp, ← Spec.map_id]
      congr 1
      exact CommRingCat.hom_ext (RingHom.ext fun x => e.apply_symm_apply x)
  haveI : IsOpenImmersion (incl ≫ f) := inferInstance
  have hstruct : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K (∀ j, R j)))
      = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    rw [hf, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun z => e.symm.commutes z)
  have hres := geometrically_connectedSpace_component_of_pi K R hRc hR (incl ≫ f) pt
    (range_comp_iso_eq_connectedComponent f incl pt hrange)
  rwa [Category.assoc, hstruct] at hres

end PiScheme

end VasiuICM

end

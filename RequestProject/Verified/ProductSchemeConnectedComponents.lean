import RequestProject.Verified.GeometricallyConnectedPolynomialLocalization

/-!
# Connected components of the spectrum of a product, and their geometric connectedness

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712: *"each connected component of
  `Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"*.  This
  repository carries the clause as the field
  `VasiuICM.Va3GenericComponentComparison.coverComponentOverK0_geometricallyConnected`.
* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*): the selected component of
  the relevant fibre must stay connected after every extension of the base
  field.

`RequestProject/Verified/GeometricallyConnectedPolynomialLocalization.lean`
proves geometric connectedness for *one* component presented by a polynomial
localization.  The source clause quantifies over *all* connected components of a
base that has already split.  This module supplies the missing combinatorial
step in the case the repository actually needs: a base whose coordinate ring is
a product of two factors, each of which is geometrically connected over the base
field.  The conclusion is that *every* connected component of the spectrum is
isomorphic, over the base field, to the spectrum of one of the two factors, and
hence is geometrically connected.

Main results.

* `VasiuICM.algEquivProdQuotient` — Chinese remainder theorem for two coprime
  ideals with zero intersection, as an isomorphism of algebras over the base.
* `VasiuICM.isClopen_range_comap_fst`, `VasiuICM.isClopen_range_comap_snd` — the
  two pieces of `Spec (R × S)` are open and closed.
* `VasiuICM.connectedComponent_eq_range_comap_fst` (and `..._snd`) — if the
  spectra of the factors are preconnected, these two pieces are exactly the
  connected components.
* `VasiuICM.geometrically_connectedSpace_component_of_prod` — every open
  immersion into `Spec (R × S)` whose range is a connected component is
  geometrically connected over the base field, provided both factors are.
* `VasiuICM.geometrically_connectedSpace_component_of_algEquiv_prod` — the same
  statement for any algebra merely *isomorphic* to a product of two such
  factors; this is the form in which the split fine level-three base is used.

Nothing here is specific to Shimura varieties: `R`, `S` and the base field are
arbitrary.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace VasiuICM

/-! ### A topological lemma -/

/-- **A clopen preconnected set containing a point is the connected component of
that point.**

Informal source: the elementary topological step behind the sentence "each
connected component of the split base is one of the two factors" used in the
proof of `prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`)
and in Va3 6.2.3. -/
theorem connectedComponent_eq_of_isClopen_of_isPreconnected {α : Type*} [TopologicalSpace α]
    {U : Set α} (hU : IsClopen U) (hcon : _root_.IsPreconnected U) {x : α} (hx : x ∈ U) :
    connectedComponent x = U :=
  Set.Subset.antisymm (hU.connectedComponent_subset hx) (hcon.subset_connectedComponent hx)

/-! ### Chinese remainder theorem as an algebra isomorphism -/

/-- **Chinese remainder theorem for two coprime ideals with zero intersection,
over a base ring.**

Informal source: the splitting of the coordinate ring of the fine level-three
base into the two cyclotomic components (§8.1 of
`Vasiu_integral_models_streamlined.tex`; Va3 6.2.3), stated over the base field
so that the resulting decomposition is one of algebras, not merely of rings. -/
def algEquivProdQuotient (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]
    (I J : Ideal A) (hcop : IsCoprime I J) (hbot : I ⊓ J = ⊥) :
    A ≃ₐ[K] (A ⧸ I) × (A ⧸ J) := by
  refine AlgEquiv.ofBijective ((Ideal.Quotient.mkₐ K I).prod (Ideal.Quotient.mkₐ K J)) ⟨?_, ?_⟩
  · intro x y hxy
    have h1 : x - y ∈ I := by
      have := congrArg Prod.fst hxy
      simpa [Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq] using! this
    have h2 : x - y ∈ J := by
      have := congrArg Prod.snd hxy
      simpa [Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq] using! this
    have hmem : x - y ∈ (⊥ : Ideal A) := hbot ▸ Ideal.mem_inf.mpr ⟨h1, h2⟩
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hmem)
  · rintro ⟨u, v⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.mp hcop
    refine ⟨a * j + b * i, ?_⟩
    have ha : a * j + b * i - a = i * (b - a) := by
      have h : a * (i + j) = a := by rw [hij, mul_one]
      linear_combination h
    have hb : a * j + b * i - b = j * (a - b) := by
      have h : b * (i + j) = b := by rw [hij, mul_one]
      linear_combination h
    apply Prod.ext
    · exact (Ideal.Quotient.eq).mpr (ha ▸ Ideal.mul_mem_right _ _ hi)
    · exact (Ideal.Quotient.eq).mpr (hb ▸ Ideal.mul_mem_right _ _ hj)

/-! ### The two pieces of the spectrum of a product -/

section Prod

variable (R S : Type u) [CommRing R] [CommRing S]

/-- **Every prime of a product ring comes from one of the two factors.**

Informal source: the two components of the split fine level-three base (§8.1 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem mem_range_comap_fst_or_snd (p : PrimeSpectrum (R × S)) :
    p ∈ Set.range (PrimeSpectrum.comap (RingHom.fst R S)) ∨
      p ∈ Set.range (PrimeSpectrum.comap (RingHom.snd R S)) := by
  obtain ⟨q, hq⟩ := (PrimeSpectrum.primeSpectrumProd R S).symm.surjective p
  rcases q with q | q
  · exact Or.inl ⟨q, by rw [← hq, PrimeSpectrum.primeSpectrumProd_symm_inl]⟩
  · exact Or.inr ⟨q, by rw [← hq, PrimeSpectrum.primeSpectrumProd_symm_inr]⟩

/-- **The two pieces of the spectrum of a product ring are disjoint.**

Informal source: the two components of the split fine level-three base (§8.1 of
`Vasiu_integral_models_streamlined.tex`). -/
theorem disjoint_range_comap_fst_snd :
    Disjoint (Set.range (PrimeSpectrum.comap (RingHom.fst R S)))
      (Set.range (PrimeSpectrum.comap (RingHom.snd R S))) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, rfl⟩ ⟨y, hy⟩
  have h1 : ((0 : R), (1 : S)) ∈ (PrimeSpectrum.comap (RingHom.fst R S) x).asIdeal := by
    show (RingHom.fst R S) (0, 1) ∈ x.asIdeal
    simp
  have h2 : ((1 : R), (0 : S)) ∈ (PrimeSpectrum.comap (RingHom.fst R S) x).asIdeal := by
    rw [← hy]
    show (RingHom.snd R S) (1, 0) ∈ y.asIdeal
    simp
  have hone : (1 : R × S) ∈ (PrimeSpectrum.comap (RingHom.fst R S) x).asIdeal := by
    have := (PrimeSpectrum.comap (RingHom.fst R S) x).asIdeal.add_mem h2 h1
    simpa using! this
  exact (PrimeSpectrum.comap (RingHom.fst R S) x).isPrime.ne_top
    ((Ideal.eq_top_iff_one _).mpr hone)

/-- **The complement of the first piece is the second one.** -/
theorem compl_range_comap_fst :
    (Set.range (PrimeSpectrum.comap (RingHom.fst R S)))ᶜ
      = Set.range (PrimeSpectrum.comap (RingHom.snd R S)) := by
  ext p
  refine ⟨fun hp => ?_, fun hp hp' => ?_⟩
  · rcases mem_range_comap_fst_or_snd R S p with h | h
    · exact absurd h hp
    · exact h
  · exact Set.disjoint_left.mp (disjoint_range_comap_fst_snd R S) hp' hp

/-- **The first piece of the spectrum of a product ring is open and closed.**

Informal source: "the base splits into two components" (§8.1 of
`Vasiu_integral_models_streamlined.tex`; Va3 6.2.3). -/
theorem isClopen_range_comap_fst :
    IsClopen (Set.range (PrimeSpectrum.comap (RingHom.fst R S))) := by
  refine ⟨?_, ?_⟩
  · rw [PrimeSpectrum.range_comap_fst]; exact PrimeSpectrum.isClosed_zeroLocus _
  · rw [← isClosed_compl_iff, compl_range_comap_fst, PrimeSpectrum.range_comap_snd]
    exact PrimeSpectrum.isClosed_zeroLocus _

/-- **The second piece of the spectrum of a product ring is open and closed.** -/
theorem isClopen_range_comap_snd :
    IsClopen (Set.range (PrimeSpectrum.comap (RingHom.snd R S))) := by
  rw [← compl_range_comap_fst]
  exact (isClopen_range_comap_fst R S).compl

/-- **The first piece is preconnected as soon as the spectrum of the first
factor is.** -/
theorem isPreconnected_range_comap_fst (hR : PreconnectedSpace (PrimeSpectrum R)) :
    _root_.IsPreconnected (Set.range (PrimeSpectrum.comap (RingHom.fst R S))) := by
  have := hR
  simpa using!
    (isPreconnected_univ (α := PrimeSpectrum R)).image (PrimeSpectrum.comap (RingHom.fst R S))
      (PrimeSpectrum.continuous_comap (RingHom.fst R S)).continuousOn

/-- **The second piece is preconnected as soon as the spectrum of the second
factor is.** -/
theorem isPreconnected_range_comap_snd (hS : PreconnectedSpace (PrimeSpectrum S)) :
    _root_.IsPreconnected (Set.range (PrimeSpectrum.comap (RingHom.snd R S))) := by
  have := hS
  simpa using!
    (isPreconnected_univ (α := PrimeSpectrum S)).image (PrimeSpectrum.comap (RingHom.snd R S))
      (PrimeSpectrum.continuous_comap (RingHom.snd R S)).continuousOn

/-- **The connected components of the spectrum of a product of two rings with
preconnected spectra are exactly the two pieces (first factor).**

Informal source: the identification of the connected components of the split
base with the two cyclotomic factors, used in §8.1 of
`Vasiu_integral_models_streamlined.tex` and in Va3 6.2.3. -/
theorem connectedComponent_eq_range_comap_fst (hR : PreconnectedSpace (PrimeSpectrum R))
    {p : PrimeSpectrum (R × S)} (hp : p ∈ Set.range (PrimeSpectrum.comap (RingHom.fst R S))) :
    connectedComponent p = Set.range (PrimeSpectrum.comap (RingHom.fst R S)) :=
  connectedComponent_eq_of_isClopen_of_isPreconnected (isClopen_range_comap_fst R S)
    (isPreconnected_range_comap_fst R S hR) hp

/-- **The connected components of the spectrum of a product of two rings with
preconnected spectra are exactly the two pieces (second factor).** -/
theorem connectedComponent_eq_range_comap_snd (hS : PreconnectedSpace (PrimeSpectrum S))
    {p : PrimeSpectrum (R × S)} (hp : p ∈ Set.range (PrimeSpectrum.comap (RingHom.snd R S))) :
    connectedComponent p = Set.range (PrimeSpectrum.comap (RingHom.snd R S)) :=
  connectedComponent_eq_of_isClopen_of_isPreconnected (isClopen_range_comap_snd R S)
    (isPreconnected_range_comap_snd R S hS) hp

/-- **The spectrum of a product of two nontrivial rings is disconnected.**

Informal source: the fine level-three base of §8.1 of
`Vasiu_integral_models_streamlined.tex` genuinely *splits* after the scalar
extension; this records that the componentwise statement proved below is not a
disguised connectedness statement about the whole base. -/
theorem not_preconnectedSpace_primeSpectrum_prod [Nontrivial R] [Nontrivial S] :
    ¬ PreconnectedSpace (PrimeSpectrum (R × S)) := by
  intro h
  have hne : (Set.range (PrimeSpectrum.comap (RingHom.fst R S))).Nonempty :=
    Set.range_nonempty _
  have huniv := (isClopen_range_comap_fst R S).eq_univ hne
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum S) := inferInstance
  have hmem : PrimeSpectrum.comap (RingHom.snd R S) q
      ∈ Set.range (PrimeSpectrum.comap (RingHom.fst R S)) := huniv ▸ Set.mem_univ _
  exact Set.disjoint_left.mp (disjoint_range_comap_fst_snd R S) hmem ⟨q, rfl⟩

end Prod

/-! ### Geometric connectedness of every component of a split base -/

section Scheme

variable (K R S : Type u) [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

/-- The first projection of a product of two algebras, as a morphism of affine
schemes. -/
def specFst : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (R × S)) :=
  Spec.map (CommRingCat.ofHom (RingHom.fst R S))

/-- The second projection of a product of two algebras, as a morphism of affine
schemes. -/
def specSnd : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of (R × S)) :=
  Spec.map (CommRingCat.ofHom (RingHom.snd R S))

instance : IsOpenImmersion (specFst R S) := by
  letI := (RingHom.fst R S).toAlgebra
  exact IsOpenImmersion.of_isLocalization (1, 0)

instance : IsOpenImmersion (specSnd R S) := by
  letI := (RingHom.snd R S).toAlgebra
  exact IsOpenImmersion.of_isLocalization (0, 1)

theorem range_specFst :
    Set.range (specFst R S).base = Set.range (PrimeSpectrum.comap (RingHom.fst R S)) := rfl

theorem range_specSnd :
    Set.range (specSnd R S).base = Set.range (PrimeSpectrum.comap (RingHom.snd R S)) := rfl

/-- The first projection is a morphism over the base field. -/
theorem specFst_comp_structMap :
    specFst R S ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S)))
      = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [specFst, ← Spec.map_comp]
  rfl

/-- The second projection is a morphism over the base field. -/
theorem specSnd_comp_structMap :
    specSnd R S ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S)))
      = Spec.map (CommRingCat.ofHom (algebraMap K S)) := by
  rw [specSnd, ← Spec.map_comp]
  rfl

/-- **Every connected component of `Spec (R × S)` is geometrically connected
over the base field, provided both factors are.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), in the
situation where the base has already split into two geometrically connected
pieces.

Formally: `incl : W ⟶ Spec (R × S)` is an open immersion whose range is the
connected component of the image of a point of `W`; then `W → Spec K` is
geometrically connected. -/
theorem geometrically_connectedSpace_component_of_prod
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K R))))
    (hS : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K S))))
    {W : Scheme.{u}} (incl : W ⟶ Spec (CommRingCat.of (R × S))) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S)))) := by
  rcases mem_range_comap_fst_or_snd R S (incl.base pt) with hmem | hmem
  · have hr : Set.range incl.base = Set.range (specFst R S).base := by
      rw [hrange, range_specFst, connectedComponent_eq_range_comap_fst R S hRc hmem]
    have hfac : (IsOpenImmersion.isoOfRangeEq incl (specFst R S) hr).hom ≫
        (specFst R S ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S))))
        = incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S))) := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    refine geometrically_connectedSpace_of_iso_over_base _ hfac ?_
    rw [specFst_comp_structMap]
    exact hR
  · have hr : Set.range incl.base = Set.range (specSnd R S).base := by
      rw [hrange, range_specSnd, connectedComponent_eq_range_comap_snd R S hSc hmem]
    have hfac : (IsOpenImmersion.isoOfRangeEq incl (specSnd R S) hr).hom ≫
        (specSnd R S ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S))))
        = incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S))) := by
      rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    refine geometrically_connectedSpace_of_iso_over_base _ hfac ?_
    rw [specSnd_comp_structMap]
    exact hS

end Scheme

section Transport

/-- **A connected component stays a connected component after composing with an
isomorphism of schemes.**

Informal source: the transport of the selected component along the
identifications used in Va3 Lemma 6.2.3 and in §8.1 of
`Vasiu_integral_models_streamlined.tex`. -/
theorem range_comp_iso_eq_connectedComponent {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f]
    {W : Scheme.{u}} (incl : W ⟶ X) (pt : W)
    (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    Set.range (incl ≫ f).base = connectedComponent ((incl ≫ f).base pt) := by
  have hcomp : Set.range (incl ≫ f).base = f.base '' Set.range incl.base := by
    simp [Set.range_comp]
  have himg : f.homeomorph '' connectedComponent (incl.base pt)
      = connectedComponent (f.homeomorph (incl.base pt)) := by
    have h := (f.homeomorph).image_connectedComponentIn (s := Set.univ)
      (x := incl.base pt) (Set.mem_univ _)
    rw [connectedComponentIn_univ, Set.image_univ, (f.homeomorph).surjective.range_eq,
      connectedComponentIn_univ] at h
    exact h
  rw [hcomp, hrange]
  exact himg

variable (K A R S : Type u) [Field K] [CommRing A] [CommRing R] [CommRing S]
  [Algebra K A] [Algebra K R] [Algebra K S]

/-- **Every connected component of `Spec A` is geometrically connected over the
base field, when `A` is isomorphic to a product of two geometrically connected
factors.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).  This is
the form applied to the split fine level-three base of this repository, whose
coordinate ring is only *isomorphic* to a product of two cyclotomic
components. -/
theorem geometrically_connectedSpace_component_of_algEquiv_prod
    (e : A ≃ₐ[K] R × S)
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K R))))
    (hS : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K S))))
    {W : Scheme.{u}} (incl : W ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (incl ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  -- the isomorphism of affine schemes induced by `e`
  set f : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (R × S)) :=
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
  have hrange' : Set.range (incl ≫ f).base = connectedComponent ((incl ≫ f).base pt) :=
    range_comp_iso_eq_connectedComponent f incl pt hrange
  have hstruct : f ≫ Spec.map (CommRingCat.ofHom (algebraMap K (R × S)))
      = Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
    rw [hf, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun z => e.symm.commutes z)
  have hres := geometrically_connectedSpace_component_of_prod K R S hRc hSc hR hS
    (incl ≫ f) pt hrange'
  rwa [Category.assoc, hstruct] at hres

/-- **An algebra isomorphic to a product of two nontrivial factors has
disconnected spectrum.**

Informal source: the fine level-three base of §8.1 of
`Vasiu_integral_models_streamlined.tex` splits after the scalar extension, so
the geometric-connectedness clause of Va3 6.2.3 really has to be proved
component by component. -/
theorem not_preconnectedSpace_primeSpectrum_of_algEquiv_prod
    [Nontrivial R] [Nontrivial S] (e : A ≃ₐ[K] R × S) :
    ¬ PreconnectedSpace (PrimeSpectrum A) := by
  intro h
  refine not_preconnectedSpace_primeSpectrum_prod R S ?_
  have hh : PrimeSpectrum A ≃ₜ PrimeSpectrum (R × S) :=
    PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv
  exact ⟨by
    simpa [Set.image_univ, hh.surjective.range_eq] using!
      (isPreconnected_univ (α := PrimeSpectrum A)).image hh hh.continuous.continuousOn⟩

/-- **Every connected component of a scheme isomorphic over `Spec K` to the
spectrum of a product of two geometrically connected factors is geometrically
connected.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712).  The scheme appearing there is not literally an
affine spectrum, but is identified with one over the base; this version takes
that identification as input. -/
theorem geometrically_connectedSpace_component_of_iso_prod
    {Y : Scheme.{u}} {g : Y ⟶ Spec (CommRingCat.of K)}
    (E : Y ≅ Spec (CommRingCat.of A))
    (hE : E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = g)
    (e : A ≃ₐ[K] R × S)
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K R))))
    (hS : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K S))))
    {W : Scheme.{u}} (incl : W ⟶ Y) [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z) (incl ≫ g) := by
  haveI : IsOpenImmersion (incl ≫ E.hom) := inferInstance
  have h := geometrically_connectedSpace_component_of_algEquiv_prod K A R S e hRc hSc hR hS
    (incl ≫ E.hom) pt (range_comp_iso_eq_connectedComponent E.hom incl pt hrange)
  rwa [Category.assoc, hE] at h

end Transport

/-! ### The base change of an affine scheme to a larger field -/

section Pullback

open scoped TensorProduct

variable (k A K0 : Type u) [Field k] [CommRing A] [Algebra k A] [Field K0] [Algebra k K0]

/-- **The base change of `Spec A` to `Spec K₀` is the spectrum of `K₀ ⊗ A`.**

Informal source: the passage to Va3's comparison base `K₀` in Lemma 6.2.3, for
an affine cover. -/
def pullbackBaseChangeIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K0)))
      ≅ Spec (CommRingCat.of (K0 ⊗[k] A)) :=
  (pullbackSymmetry _ _).trans (pullbackSpecIso k K0 A)

/-- **That identification is one over `Spec K₀`.** -/
theorem pullbackBaseChangeIso_hom_structMap :
    (pullbackBaseChangeIso k A K0).hom
        ≫ Spec.map (CommRingCat.ofHom (algebraMap K0 (K0 ⊗[k] A)))
      = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
          (Spec.map (CommRingCat.ofHom (algebraMap k K0))) := by
  rw [pullbackBaseChangeIso, Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst',
    pullbackSymmetry_hom_comp_fst]

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra K0 R] [Algebra K0 S]

/-- **Va3 6.2.3's geometric-connectedness clause for an affine cover that splits
over the comparison base.**

Informal source: the clause *"each connected component of
`Sh_{H₁}(G₁,X₁)_{E(G₂,X₂)} K₀` is geometrically connected over `K₀`"* of
Va3 Lemma 6.2.3 (line 4712), equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).

Formally: if the base change `K₀ ⊗_k A` of an affine cover `Spec A` over `Spec k`
is isomorphic, as a `K₀`-algebra, to a product of two factors with preconnected
spectra which are geometrically connected over `K₀`, then every connected
component of the base change `Spec A ×_{Spec k} Spec K₀` is geometrically
connected over `K₀`.  No connectedness whatever is assumed of `Spec A`; in the
modular application it genuinely splits. -/
theorem geometrically_connectedSpace_component_pullback_of_algEquiv_prod
    (e : (K0 ⊗[k] A) ≃ₐ[K0] R × S)
    (hRc : PreconnectedSpace (PrimeSpectrum R)) (hSc : PreconnectedSpace (PrimeSpectrum S))
    (hR : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K0 R))))
    (hS : geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (Spec.map (CommRingCat.ofHom (algebraMap K0 S))))
    {W : Scheme.{u}}
    (incl : W ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K0))))
    [IsOpenImmersion incl]
    (pt : W) (hrange : Set.range incl.base = connectedComponent (incl.base pt)) :
    geometrically (fun Z : Scheme.{u} => ConnectedSpace Z)
      (incl ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K0)))) :=
  geometrically_connectedSpace_component_of_iso_prod K0 (K0 ⊗[k] A) R S
    (pullbackBaseChangeIso k A K0) (pullbackBaseChangeIso_hom_structMap k A K0)
    e hRc hSc hR hS incl pt hrange

end Pullback

end VasiuICM

end

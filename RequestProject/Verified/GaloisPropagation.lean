import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.RingTheory.Invariant.Basic
import RequestProject.Verified.AffineEtaleLocus

/-!
# Finite Galois propagation of étaleness at a prime (protocol §5–§8, §13)

This file discharges the previously `Open` interface `GaloisPropagatesEtaleness`
by *proving*, over one fixed extension `A → B` carrying a genuine finite
**`A`-linear** Galois action, that étaleness at a prime `𝔮` is invariant under
the induced action on primes, and hence — under transitivity of the action on the
primes above a fixed base prime `𝔭` — a single étale branch above `𝔭` forces
*every* branch above `𝔭` to be étale.

Everything here is genuine verified mathematics (no `sorry`, no new axioms); it
refers to the concrete localized-map étaleness notion `EtaleAtPrime A B 𝔮` of
`AffineEtaleLocus.lean`.

## Contents

* `primeTransform σ q` — the action of an `A`-algebra automorphism `σ : B ≃ₐ[A] B`
  on a prime ideal `𝔮 ⊆ B`, defined as `𝔮.comap σ.symm` (protocol §5).
* `primeTransform_isPrime`, `primeTransform_comap` — the action lands in primes and
  preserves the contraction to `A` (protocol §5, items 1–2).
* `primeTransform_one`, `primeTransform_trans` — it respects identity and
  composition (protocol §5, items 3–4).
* `primeCompl_map`, `locAlgEquiv` — the `A`-algebra equivalence of localizations
  `B_{primeTransform σ 𝔮} ≃ₐ[A] B_𝔮` induced by `σ` (protocol §6).
* `etaleAtPrime_primeTransform` — étaleness at `𝔮` transports to étaleness at
  `primeTransform σ 𝔮` (protocol §7): the localized `A_𝔭`-algebra map at
  `primeTransform σ 𝔮` is `A_𝔭`-algebra equivalent to the one at `𝔮`, and
  `Algebra.Etale` transports across `A_𝔭`-algebra equivalences
  (`etaleAtPrime_of_equiv`).
* `FiniteGaloisAlgebraData A B G` — concrete finite `A`-linear Galois-cover data
  (protocol §4): a homomorphism `G →* (B ≃ₐ[A] B)`, module-finiteness, and (as a
  structured field, protocol §4) transitivity of the induced action on the primes
  above each base prime.
* `etaleAtPrime_of_same_galois_orbit` — two primes in the same `G`-orbit are
  simultaneously étale (protocol §7).
* `all_branches_etale_of_one` — one étale branch above `𝔭` ⟹ every branch above
  `𝔭` is étale (protocol §8, the acceptance target).
-/

namespace VasiuICM.Verified

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **Action of an `A`-algebra automorphism on a prime ideal** (protocol §5).

For `σ : B ≃ₐ[A] B`, the pushforward of `𝔮 ⊆ B` is `𝔮.comap σ.symm`
(equivalently the set-image `σ '' 𝔮`).  This is the action used to describe the
Galois orbit of a prime. -/
def primeTransform (σ : B ≃ₐ[A] B) (q : Ideal B) : Ideal B :=
  Ideal.comap (σ.symm : B →+* B) q

/-- **`primeTransform` preserves primeness** (protocol §5, item 1). -/
instance primeTransform_isPrime (σ : B ≃ₐ[A] B) (q : Ideal B) [q.IsPrime] :
    (primeTransform σ q).IsPrime := by
  unfold primeTransform; infer_instance

/-- **`primeTransform` preserves the contraction to `A`** (protocol §5, item 2).

Because `σ` is an `A`-algebra map, `σ⁻¹ ∘ (algebraMap A B) = algebraMap A B`, so
the base prime `𝔭 = 𝔮 ∩ A` is unchanged by the action. -/
theorem primeTransform_comap (σ : B ≃ₐ[A] B) (q : Ideal B) :
    (primeTransform σ q).comap (algebraMap A B) = q.comap (algebraMap A B) := by
  unfold primeTransform
  rw [Ideal.comap_comap]
  congr 1
  ext a
  simp [AlgEquiv.commutes]

/-- **`primeTransform` respects the identity** (protocol §5, item 3). -/
theorem primeTransform_one (q : Ideal B) :
    primeTransform (AlgEquiv.refl : B ≃ₐ[A] B) q = q := by
  unfold primeTransform
  simp

/-- **`primeTransform` respects composition** (protocol §5, item 3). -/
theorem primeTransform_trans (σ τ : B ≃ₐ[A] B) (q : Ideal B) :
    primeTransform (σ.trans τ) q = primeTransform τ (primeTransform σ q) := by
  unfold primeTransform
  rw [Ideal.comap_comap]
  rfl

/-- **`σ` maps the prime complement of `primeTransform σ q` onto that of `q`**
(protocol §6).  This is the submonoid-image identity underlying the localization
equivalence at conjugate primes. -/
theorem primeCompl_map (σ : B ≃ₐ[A] B) (q : Ideal B) [q.IsPrime] :
    Submonoid.map (σ.symm : B →+* B) (primeTransform σ q).primeCompl = q.primeCompl := by
  ext x
  simp only [Submonoid.mem_map, Ideal.primeCompl]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [primeTransform, Ideal.mem_comap] using! hy
  · intro hx
    exact ⟨σ x, by simpa [primeTransform, Ideal.mem_comap] using! hx, by simp⟩

/-- **The `A`-algebra equivalence of localizations at conjugate primes**
(protocol §6).

`σ : B ≃ₐ[A] B` carries the prime complement of `primeTransform σ q` to that of
`q` (`primeCompl_map`), hence induces an `A`-algebra equivalence
`B_{primeTransform σ q} ≃ₐ[A] B_q` of the localizations. -/
noncomputable def locAlgEquiv (σ : B ≃ₐ[A] B) (q : Ideal B) [q.IsPrime] :
    Localization.AtPrime (primeTransform σ q) ≃ₐ[A] Localization.AtPrime q :=
  IsLocalization.algEquivOfAlgEquiv (A := A) (M := (primeTransform σ q).primeCompl)
    (T := q.primeCompl) (Localization.AtPrime (primeTransform σ q)) (Localization.AtPrime q)
    σ.symm (primeCompl_map σ q)

/-- **The `A → A_𝔭 → B_𝔮` scalar tower for the localized map** (helper).

The localized map `A_𝔭 → B_𝔮` (`locAlg`) sits in a scalar tower under `A`, since
`Localization.localRingHom` sends the image of `A` in `A_𝔭` to the image of `A` in
`B_𝔮`. -/
private theorem locAlg_tower (q : Ideal B) [q.IsPrime] :
    letI := locAlg A B q
    IsScalarTower A (Localization.AtPrime (q.comap (algebraMap A B))) (Localization.AtPrime q) := by
  letI := locAlg A B q
  apply IsScalarTower.of_algebraMap_eq; intro x
  show algebraMap B _ (algebraMap A B x) = _
  rw [← Localization.localRingHom_to_map (q.comap (algebraMap A B)) q (algebraMap A B) rfl x]; rfl

/-- **Galois propagation of étaleness at a prime** (protocol §7).

If `A → B` is scheme-theoretically étale at `𝔮`, then it is étale at the
conjugate prime `primeTransform σ 𝔮`.  The proof transports
`Algebra.FormallyEtale A (Localization.AtPrime q)` across the `A`-algebra
localization equivalence `locAlgEquiv σ q`; it does not assert finite presentation
of either local-ring map. -/
theorem etaleAtPrime_primeTransform (σ : B ≃ₐ[A] B) (q : Ideal B) [q.IsPrime]
    (h : EtaleAtPrime A B q) : EtaleAtPrime A B (primeTransform σ q) := by
  obtain ⟨q₁, hq₁⟩ : ∃ (q₁ : Ideal B) (hq₁ : q₁.IsPrime), q₁ = primeTransform σ q := by
    exact ⟨ _, inferInstance, rfl ⟩;
  obtain ⟨hq₁_prime, hq₁_eq⟩ := hq₁;
  obtain ⟨q₁, hq₁⟩ : ∃ (q₁ : Ideal B) (hq₁ : q₁.IsPrime), q₁ = primeTransform σ q ∧ Algebra.IsEtaleAt A q₁ := by
    have h_equiv : Algebra.FormallyEtale A (Localization.AtPrime q) := by
      convert h;
      all_goals first | rfl | exact Iff.rfl | simp [EtaleAtPrime] | exact ⟨fun h => h, fun h => h⟩
    have h_equiv : Algebra.FormallyEtale A (Localization.AtPrime q₁) := by
      have h_equiv : Nonempty (Localization.AtPrime q₁ ≃ₐ[A] Localization.AtPrime q) := by
        exact ⟨ hq₁_eq ▸ locAlgEquiv σ q ⟩
      obtain ⟨ e ⟩ := h_equiv;
      convert Algebra.FormallyEtale.of_equiv e.symm;
    exact ⟨ q₁, hq₁_prime, hq₁_eq, h_equiv ⟩;
  aesop

open scoped Pointwise

/-- **`primeTransform` of the `A`-algebra automorphism `MulSemiringAction.toAlgEquiv A B g`
equals the Mathlib pointwise ideal action `g • q`** (protocol §4, the convention
bridge).

This identifies the file's `primeTransform` action (used in the propagation
theorems) with Mathlib's pointwise `MulSemiringAction` action on ideals
(`Ideal.pointwise_smul_eq_comap`), so that Mathlib's invariant-ring transitivity
theorem can be transported to the `primeTransform` formulation. -/
theorem primeTransform_toAlgEquiv_eq_pointwise_smul
    {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (g : G) (q : Ideal B) :
    primeTransform (MulSemiringAction.toAlgEquiv A B g) q = g • q := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  unfold primeTransform
  rw [Ideal.mem_comap]
  show (MulSemiringAction.toAlgEquiv A B g).symm x ∈ q ↔ _
  congr! 2

/-- **The `A`-linear Galois action as a monoid homomorphism** (protocol §4).

From a `MulSemiringAction G B` that commutes with the `A`-scalar action
(`SMulCommClass G A B`), each `g : G` acts as an `A`-algebra automorphism
`MulSemiringAction.toAlgEquiv A B g`, and this assignment is a monoid
homomorphism `G →* (B ≃ₐ[A] B)`. -/
def galoisActionHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    G →* (B ≃ₐ[A] B) where
  toFun g := MulSemiringAction.toAlgEquiv A B g
  map_one' := by ext b; simp
  map_mul' g h := by ext b; simp [mul_smul]

/-- **Finite group-quotient data based on an actual invariant ring** (protocol §4,
deliverable 5).

`FiniteGroupQuotientData A B G` records that a finite group `G` acts on the ring
`B` by ring automorphisms commuting with the `A`-scalar action
(`MulSemiringAction G B`, `SMulCommClass G A B`, `Finite G`), that `B` is
module-finite over `A`, and — crucially — that `A` *is* the ring of invariants
(`Algebra.IsInvariant A B G`: every `G`-fixed element of `B` lies in the image of
`A`).  Under a `FaithfulSMul A B` hypothesis this yields the genuine invariant-ring
equivalence `A ≃+* FixedPoints.subring B G` (`FiniteGroupQuotientData.fixedRingEquiv`).

Unlike the earlier surrogate, prime-fibre transitivity is **not** a field here: it
is *derived* as the theorem `primes_transitive_of_fixedRing`. -/
structure FiniteGroupQuotientData (A B G : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] : Prop where
  /-- `B` is module-finite over `A`. -/
  finite : Module.Finite A B
  /-- `A` is the ring of invariants: every `G`-fixed element of `B` is in the
  image of `A`. -/
  isInvariant : Algebra.IsInvariant A B G
  /-- The structure map `A → B` is injective (an inclusion of domains in the
  source-specific setting).  This is exactly the injectivity needed to make the
  displayed identification `A ≃ B^G` correct. -/
  algebraMap_injective : Function.Injective (algebraMap A B)

/-- **The canonical ring map `A → FixedPoints.subring B G`** (protocol §4).

Because the `G`-action commutes with the `A`-scalar action, `algebraMap A B a` is
`G`-fixed for every `a`, so `algebraMap A B` corestricts to a ring homomorphism
from `A` into the invariant subring. -/
def fixedRingHom (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
    {G : Type*} [Group G] [MulSemiringAction G B] [SMulCommClass G A B] :
    A →+* FixedPoints.subring B G where
  toFun a := ⟨algebraMap A B a, by
    intro g
    rw [Algebra.algebraMap_eq_smul_one, smul_comm]; simp⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- **The invariant-ring equivalence `A ≃+* FixedPoints.subring B G`** (protocol §4,
deliverable 5).

With `A` the ring of invariants (`Algebra.IsInvariant`) and the structure map
injective (the `algebraMap_injective` field of the data), the corestriction
`fixedRingHom` is a ring isomorphism onto the invariant subring, and by
construction it preserves the given algebra map (its underlying map is
`algebraMap A B`).  Injectivity now comes from the structure itself, so no extra
`FaithfulSMul A B` typeclass is needed at the use site. -/
noncomputable def FiniteGroupQuotientData.fixedRingEquiv
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    (D : FiniteGroupQuotientData A B G) :
    A ≃+* FixedPoints.subring B G :=
  haveI := D.isInvariant
  RingEquiv.ofBijective (fixedRingHom A B) (by
    constructor
    · intro x y h
      exact D.algebraMap_injective (congrArg Subtype.val h)
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) b hb
      exact ⟨a, Subtype.ext ha⟩)

/-- **Prime-fibre transitivity from the invariant-ring hypotheses** (protocol §4,
deliverables 5–6; the alternate acceptance target).

For a finite group `G` acting on `B` with `A` the ring of invariants, any two
primes `q₁, q₂ ⊆ B` lying over the same prime `p ⊆ A` are `G`-conjugate:
`q₂ = primeTransform (galoisActionHom A B g) q₁` for some `g`.

This discharges what used to be the `primes_transitive` field.  The proof invokes
Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq` (the classical
invariant-ring orbit theorem: `G` acts transitively on the primes above a given
prime of `B^G`), and rewrites the pointwise action into the `primeTransform`
formulation via `primeTransform_toAlgEquiv_eq_pointwise_smul`. -/
theorem primes_transitive_of_fixedRing
    {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    (D : FiniteGroupQuotientData A B G)
    (p : Ideal A) [p.IsPrime]
    (q₁ q₂ : Ideal B) [q₁.IsPrime] [q₂.IsPrime]
    (h₁ : q₁.comap (algebraMap A B) = p)
    (h₂ : q₂.comap (algebraMap A B) = p) :
    ∃ g : G, q₂ = primeTransform (galoisActionHom A B g) q₁ := by
  haveI := D.isInvariant
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G q₁ q₂
    (by rw [Ideal.under_def, Ideal.under_def, h₁, h₂])
  exact ⟨g, by
    show q₂ = primeTransform (MulSemiringAction.toAlgEquiv A B g) q₁
    rw [primeTransform_toAlgEquiv_eq_pointwise_smul]; exact hg⟩

/-- **Concrete finite `A`-linear Galois-cover data with derived transitivity**
(protocol §4).

`FiniteGaloisAlgebraData A B G` is the invariant-ring data
`FiniteGroupQuotientData A B G` (a finite `G`-action commuting with `A`,
module-finiteness of `B/A`, and `A = B^G`).  Prime-fibre transitivity is **no
longer a field**: it is the derived lemma `FiniteGaloisAlgebraData.primes_transitive`
(via `primes_transitive_of_fixedRing`).  The `A`-linear Galois action is the monoid
homomorphism `FiniteGaloisAlgebraData.action = galoisActionHom A B`.

This is the honest, `A`-linear replacement for the earlier `MulSemiringAction`
interface that did not fix `A`, and for the earlier surrogate whose transitivity
was an unproved field. -/
structure FiniteGaloisAlgebraData (A B G : Type*)
    [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B] : Prop
    extends FiniteGroupQuotientData A B G

variable {G : Type*} [Group G] [Finite G]

/-- **The `A`-linear Galois action of the cover** (protocol §4). -/
def FiniteGaloisAlgebraData.action
    [MulSemiringAction G B] [SMulCommClass G A B]
    (_D : FiniteGaloisAlgebraData A B G) : G →* (B ≃ₐ[A] B) :=
  galoisActionHom A B

/-- **Prime-fibre transitivity of the Galois cover** (protocol §4), now a derived
lemma rather than a structure field.  Obtained from `primes_transitive_of_fixedRing`. -/
theorem FiniteGaloisAlgebraData.primes_transitive
    [MulSemiringAction G B] [SMulCommClass G A B]
    (D : FiniteGaloisAlgebraData A B G)
    (p : Ideal A) [p.IsPrime]
    (q₁ q₂ : Ideal B) (_ : q₁.IsPrime) (_ : q₂.IsPrime)
    (h₁ : q₁.comap (algebraMap A B) = p)
    (h₂ : q₂.comap (algebraMap A B) = p) :
    ∃ g : G, q₂ = primeTransform (D.action g) q₁ :=
  primes_transitive_of_fixedRing D.toFiniteGroupQuotientData p q₁ q₂ h₁ h₂

/-- **Étaleness is a Galois-orbit invariant** (protocol §7).

If `q₂` is in the `G`-orbit of `q₁` (`q₂ = primeTransform (action g) q₁` for some
`g`), then étaleness at `q₁` implies étaleness at `q₂`. -/
theorem etaleAtPrime_of_same_galois_orbit
    [MulSemiringAction G B] [SMulCommClass G A B]
    (D : FiniteGaloisAlgebraData A B G)
    {q₁ q₂ : Ideal B} [q₁.IsPrime] [q₂.IsPrime]
    (hsame : ∃ g : G, q₂ = primeTransform (D.action g) q₁)
    (h₁ : EtaleAtPrime A B q₁) : EtaleAtPrime A B q₂ := by
  obtain ⟨g, rfl⟩ := hsame
  exact etaleAtPrime_primeTransform (D.action g) q₁ h₁

/-- **One étale branch ⟹ all branches étale** (protocol §8, acceptance target).

Given finite `A`-linear Galois data `D`, a base prime `𝔭`, and one prime `q₀`
over `𝔭` at which `A → B` is étale, every prime `q` over `𝔭` is étale.

The proof uses only verified inputs: the derived transitivity
`FiniteGaloisAlgebraData.primes_transitive` (a `g` with
`q = primeTransform (action g) q₀`) and the orbit invariance
`etaleAtPrime_of_same_galois_orbit`. It requires no `2`-group hypothesis. -/
theorem all_branches_etale_of_one
    [MulSemiringAction G B] [SMulCommClass G A B]
    (D : FiniteGaloisAlgebraData A B G)
    {p : Ideal A} [p.IsPrime]
    (q₀ : Ideal B) [q₀.IsPrime]
    (hq₀ : q₀.comap (algebraMap A B) = p)
    (het : EtaleAtPrime A B q₀) :
    ∀ (q : Ideal B) [q.IsPrime],
      q.comap (algebraMap A B) = p → EtaleAtPrime A B q := by
  intro q hqp hq
  exact etaleAtPrime_of_same_galois_orbit D
    (D.primes_transitive p q₀ q inferInstance ‹_› hq₀ hq) het

end VasiuICM.Verified
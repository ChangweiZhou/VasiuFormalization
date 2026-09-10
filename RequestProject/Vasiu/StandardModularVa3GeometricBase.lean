import RequestProject.Vasiu.StandardModularVa3ComparisonBase

/-!
# Va3's geometric comparison base `K₀` as an actual `Va3GeometricComparisonBase`

`StandardModularVa3ComparisonBase` constructs Va3's field
`K₀ = Frac(W(𝔽̄_p))` (Va3, `Va3_src/Va3_2003.tex`, line 664), proves it has
characteristic zero, that it contains a primitive cube root of unity for
`p ≠ 3`, that the fine level-three component field `ℚ[X]/(X²+X+1)` embeds into
it, and that the modular reflex-prime local ring `O = (basePrime p hp).localRing`
embeds into it along `ℤ_(p) ↪ ℚ ↪ K₀`.  What was missing there was the
arithmetic structure morphism `Spec K₀ ⟶ Spec Frac(O) = ICMGeometry.genericBase O`
turning that field into an actual

`VasiuICM.Va3GeometricComparisonBase O`,

the field `comparisonBase` of `Va3GenericComponentComparison`, at which Va3
Lemma 6.2.3 (line 4712) compares connected components and invokes geometric
connectedness.

The obstruction recorded previously was that instance search does not supply
`IsFractionRing O (FractionRing O)` at this particular carrier: `O` is a
localization of a ring of integers at a prime, and the `Algebra` instance that
search finds on `FractionRing O` at that carrier is the Dedekind-domain
`Localization.AtPrime`-to-fraction-field algebra structure, not the tautological
localization one, so the tautological `IsLocalization` instance does not apply
to it.  `fractionRingLift` below sidesteps the mismatch honestly: the lift is
constructed once, generically, for an arbitrary domain — where the tautological
structure *is* the one instance search finds — and the resulting ring
homomorphism `FractionRing O →+* K` carries no `Algebra` instance in its type,
so it specializes to the modular carrier without any diamond.

Contents:

* `fractionRingLift` — the fraction-field extension of an injective ring
  homomorphism from a domain into a field;
* `modularComparisonBase` — Va3's `K₀` as a `Va3GeometricComparisonBase` at the
  fixed modular reflex prime;
* `targetComparisonBase` — the same object at the exact index
  `D.targetPrime.localRing` of a modular transfer datum, i.e. at the exact
  index `(targetReflexGaloisBase D).extensionRing` at which the field
  `comparisonBase` of `Va3GenericComponentComparison` is consumed;
* `componentField_embeds_in_comparisonBase` — the arithmetic point of the
  repaired contract at the modular indices: the reflex-generated Galois base
  `E` is trivial (`StandardModularVa3ReflexGaloisBase`), while the
  component-splitting cyclotomic field `ℚ(ζ₃)` embeds into the *geometric*
  comparison base `K₀`.  The two bases are kept apart.

No component comparison, and no geometric-connectedness statement about any
modular scheme, is asserted here: this module supplies the base, not the
clause stated over it.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry

namespace VasiuICM.StandardModularVa3ComparisonBase

open ModularCurveLiteralSemantics StandardModularVa3ReflexGaloisBase

/-- **The fraction-field extension of an injective map of a domain into a
field.**  Stated for an arbitrary domain so that the tautological localization
structure of `FractionRing O` is the one used; the conclusion is a bare ring
homomorphism and therefore transports to any carrier. -/
def fractionRingLift {O : Type} [CommRing O] [IsDomain O] {K : Type} [Field K]
    (g : O →+* K) (hg : Function.Injective g) : FractionRing O →+* K :=
  IsFractionRing.lift hg

/-- A homomorphism of fields is injective, so the fraction-field extension is
an embedding of `Frac(O)` into `K`. -/
theorem fractionRingLift_injective {O : Type} [CommRing O] [IsDomain O]
    {K : Type} [Field K] (g : O →+* K) (hg : Function.Injective g) :
    Function.Injective (fractionRingLift g hg) :=
  (fractionRingLift g hg).injective

variable (p : ℕ) [hpf : Fact p.Prime]

/-- The structure morphism of Va3's comparison base at the fixed modular
reflex prime: the extension to `Frac(O)` of the embedding
`O ↪ ℤ_(p) ↪ ℚ ↪ K₀`. -/
def genericBaseToK0 (hp' : p.Prime) :
    FractionRing ((basePrime p hp').localRing) →+* wittFractionField p :=
  fractionRingLift (localRingToK0 p hp') (localRingToK0_injective p hp')

theorem genericBaseToK0_injective (hp' : p.Prime) :
    Function.Injective (genericBaseToK0 p hp') :=
  fractionRingLift_injective _ _

/-- **Va3's geometric comparison base `K₀` at the fixed modular reflex
prime.**  The field is `Frac(W(𝔽̄_p))` and the structure morphism is
`Spec` of the fraction-field extension of the modular reflex-prime
embedding. -/
def modularComparisonBase (hp' : p.Prime) :
    Va3GeometricComparisonBase ((basePrime p hp').localRing) where
  K0 := wittFractionField p
  toGenericBase := Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp'))

@[simp]
theorem modularComparisonBase_K0 (hp' : p.Prime) :
    (modularComparisonBase p hp').K0 = wittFractionField p := rfl

@[simp]
theorem modularComparisonBase_toGenericBase (hp' : p.Prime) :
    (modularComparisonBase p hp').toGenericBase =
      Spec.map (CommRingCat.ofHom (genericBaseToK0 p hp')) := rfl

variable {p}
variable {hp : p.Prime} {Lb : GoodEmbeddingBoundary}
variable {B : ModelGeometryBoundary boundary}

/-- **Va3's geometric comparison base at the exact index of a modular transfer
datum.**  Since the target prime is the base prime
(`StandardModularVa3Arithmetic.targetPrime_eq`), the base constructed above
lives at `D.targetPrime.localRing`, which is exactly
`(targetReflexGaloisBase D).extensionRing`, the index at which the field
`comparisonBase` of `Va3GenericComponentComparison` is consumed. -/
def targetGenericToK0 (D : CorrectedPreabelianTransferData p hp boundary Lb B)
    (hbase : D.basePrime = basePrime p hp) :
    FractionRing D.targetPrime.localRing →+* wittFractionField p := by
  rw [StandardModularVa3Arithmetic.targetPrime_eq D, hbase]
  exact genericBaseToK0 p hp

/-- **Va3's geometric comparison base at the exact index of a modular transfer
datum.** -/
def targetComparisonBase (D : CorrectedPreabelianTransferData p hp boundary Lb B)
    (hbase : D.basePrime = basePrime p hp) :
    Va3GeometricComparisonBase D.targetPrime.localRing where
  K0 := wittFractionField p
  toGenericBase := Spec.map (CommRingCat.ofHom (targetGenericToK0 D hbase))

@[simp]
theorem targetComparisonBase_K0
    (D : CorrectedPreabelianTransferData p hp boundary Lb B)
    (hbase : D.basePrime = basePrime p hp) :
    (targetComparisonBase D hbase).K0 = wittFractionField p := rfl

/-- The comparison base is available at the exact carrier of the constructed
reflex-generated Galois base, which is the literal index of the field
`comparisonBase` of `Va3GenericComponentComparison`. -/
def reflexGaloisComparisonBase
    (D : CorrectedPreabelianTransferData p hp boundary Lb B)
    (hbase : D.basePrime = basePrime p hp) :
    Va3GeometricComparisonBase (targetReflexGaloisBase D).extensionRing :=
  targetComparisonBase D hbase

/-- **The two bases of Va3 6.2.3 stay apart at the modular indices.**

The reflex-generated Galois base `E` is trivial: its Galois group is trivial
and its structure map is the identity.  The component-splitting cyclotomic
field `ℚ(ζ₃) = ℚ[X]/(X²+X+1)` is nevertheless embedded in the geometric
comparison base `K₀`, for every `p ≠ 3`.  So the cyclotomic component field is
*not* obtained by enlarging `E`, and nothing in this development substitutes it
for the reflex-generated extension. -/
theorem componentField_embeds_in_comparisonBase
    (D : CorrectedPreabelianTransferData p hp boundary Lb B) (hp3 : p ≠ 3) :
    Subsingleton (targetReflexGaloisBase D).group ∧
      ∃ f : StandardModularComponentField.K →+* wittFractionField p,
        Function.Injective f :=
  ⟨targetReflexGaloisBase_subsingleton D,
    componentFieldEmbedding (p := p) hp3,
    componentFieldEmbedding_injective (p := p) hp3⟩

end VasiuICM.StandardModularVa3ComparisonBase

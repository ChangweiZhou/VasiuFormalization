# Va2 4.3.6(3): amalgamated sums and corrected AE.3

## Exact argument recovered from Va2

The relevant paragraph follows the proof of overlap equality (`IND`).  In full mathematical content it says:

> “From now we forget about `R₀` and `H′₀` and just use `IND` to get that `H′_R` is reductive. By induction we can assume `r=2`. As the two pullbacks over `R/(I₁+I₂)` are equal and the fibres of the local groups are connected, the fibres of `H′_R` are connected. The rings `R/Iᵢ` are strictly henselian and hence the local groups are split. This implies that `H′` itself is split: first apply [SGA 3, Vol. III, 1.5, p. 329] over `R/(I₁+I₂)` and then invert the uniformizer. Let `H″_R` be a split reductive group over `R` with generic fibre `H′`. As `H″_R` is smooth and the two local groups agree on the overlap, the amalgamated sum of `H′₁` and `H′₂` along `H′₁₂` is a reductive group over `R`, identified by [SGA 3, Vol. III, pp. 313–314] with `H″_R`. There is a natural homomorphism `q : H″_R → GL(M)` factoring through the schematic closure `H′_R`. Since `q` is a closed embedding over every `R/Iᵢ`, it is a closed embedding. Thus `H″_R` is identified with `H′_R`.”

The hypotheses immediately preceding this argument are a finite family `I₁,…,Iᵣ` of ideals, each an intersection of codimension-zero primes, with `⋂ Iᵢ=0`, and reductive local schematic closures over each `R/Iᵢ`.  Corrected AE.3 supplies equality on `R/(Iᵢ+Iⱼ)`: first over the reduction via `AUT^{ss}`, then through the nilpotent thickening.  Triple-overlap compatibility is the restriction of these actual equalities and is required for the finite limit.

## Coordinate algebra construction

For local affine coordinate algebras `Aᵢ`, with restriction maps to actual overlap algebras `Aᵢⱼ`, the global algebra is the finite equalizer

```text
{ a : ∏ i, Aᵢ | ∀ i j, resᵢⱼ(aᵢ)=resⱼᵢ(aⱼ) }.
```

Addition, multiplication, zero and one are pointwise.  Since every restriction is a ring homomorphism, compatibility is preserved.  Comultiplication, counit and antipode descend by the same equalizer argument, provided their actual local maps commute with all overlap restrictions.  This is the precise Hopf-descent boundary formalized in `AffineAmalgamatedGroup.lean`.

## Invoked scheme theorems

1. Finite affine descent/effectivity for the quotient cover determined by `⋂Iᵢ=0`, including higher-overlap cocycles.
2. [SGA 3, Vol. III, 1.5, p. 329]: split reductive group/root-datum descent in the strictly henselian local setting.
3. [SGA 3, Vol. III, pp. 313–314]: uniqueness of the split reductive group with the actual root datum and compatibility with the smooth amalgamated sum.
4. Smoothness and reductivity are local for this finite quotient cover.
5. A morphism of finite-presentation affine schemes is a closed immersion if all its actual quotient-cover pullbacks are closed immersions.
6. Generic-fibre identification descends from the local identifications.
7. Schematic-closure minimality gives `Closure(H′) ⊆ H`; flatness (equivalently, the required coordinate-ring torsion-freeness/density here) gives `H ⊆ Closure(H′)`.

The original paragraph does not spell out coordinate rings, Hopf descent, flatness descent, or the second closure inclusion.  The formal development therefore marks these exact standard scheme statements explicitly, indexed by the constructed equalizer.  It does not postulate an unrelated global reductive closure.

## Corrections

Corrected AE.3 changes the proof of overlap equality in odd semisimple characteristic: it requires smooth, correctly dimensional projector-defined `AUT^{ss}`, the natural central isogenies, numerical torus recovery, normalized roots/big cells, and nilpotent lifting.  Any AE.6.1 use of Va2 4.3.6(3) must inherit these strengthened hypotheses.  Consequently the formal endpoint states only the corrected proposition and does not validate the original uncorrected assertion as published.

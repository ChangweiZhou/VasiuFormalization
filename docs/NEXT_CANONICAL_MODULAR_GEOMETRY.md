# Remaining geometric input for the canonical modular comparison

Status after actual origin-preserving pole pullback (2026-10-10),
built on neighbourhood checkpoint `7977032f257395fd287e1e82fca3c2d1591e3934`.

## What is already constructed

For a globally presented elliptic Weierstrass curve with an intrinsic ordered
level-three basis, `existsUnique_originalIntrinsicMarkedGroupFamilyIso`
constructs the original marked projective pullback, with its origin, addition,
and multiplication compatibility. The constructed compatible fibres and their
actual transitions are finite étale and surjective. The coefficient-three
shear acts on their points, schemes, diagram, and existing inverse limit.

`StandardModularIntegralLevelThreeProduction.genericFibreIsoFixed` already
identifies the integral level-three generic fibre with the fixed rational
level-three scheme. This comparison must be reused, not reconstructed.

## First remaining presentation hypotheses

`existsUnique_localMarkedClassifier` glues classifiers from supplied local
Weierstrass equations and supplied admissible changes of coordinates on their
overlaps. It does not construct such presentations for an arbitrary elliptic
scheme or recover the coordinate changes from arbitrary overlap isomorphisms.
The older `moduliFunctorNatIso` classifies coordinate `MarkedLevelThree` data;
its input should not be read as an arbitrary relative-dimension-one abelian
scheme.

The new origin-geometry tranche constructs the unique affine-chart restriction
of any origin-preserving isomorphism of the actual projective Weierstrass
curves. On the actual principal neighbourhood D(d) of the origin, it also
identifies the augmentation kernel with (u), proves u regular, and proves the
full equation v*d=u^3 with d restricting to 1 at the origin. These are concrete
inputs to recovering changes of variables; they do not yet prove that the
affine isomorphism has the admissible Weierstrass form. The actual original affine coordinates are now identified as d/u^2 and
d/u^3 on the punctured neighbourhood, and this map is attached to the original
projective cubic through its actual chart transition. Their strict pole bounds
2 and 3, including coefficient-sensitive obstructions over nonreduced rings,
are proved. The existing monic basis supplies the unique p(x)+q(x)y form.
The full affine-function calculation now proves that every function of bound
2 is a+b*x and every function of bound 3 is a+b*x+c*y. This remains true after
shrinking by a denominator invertible along the actual origin; corresponding
open embeddings and origin-section factorizations are constructed. For an arbitrary actual origin-preserving projective isomorphism, a principal
source neighbourhood mapping into the target parameter chart is now
constructed. Its ring epimorphism preserves augmentations and carries the
target origin ideal onto the source ideal, giving an actual unit relating the
parameters. The induced punctured map is now proved to agree with the actual affine
restriction. It transports every finite pole bound; denominator clearing and
the full filtration therefore derive x'=r+b*x and y'=s+t*x+c*y for the actual
affine pullback. The next steps are coefficient units from the inverse map
over Spec A, and the original cubic coefficient equations that identify the
map with an admissible change of variables.

A genuine geometric producer must prove that every relative-dimension-one
`AbelianSchemeCore` admits affine-local elliptic Weierstrass presentations by
actual origin- and group-preserving isomorphisms. On suitable affine refinements
of overlaps, the induced isomorphisms must be shown to arise from admissible
Weierstrass changes of variables. Relative Riemann–Roch for the zero section
and the associated pole-order filtration are the mathematical inputs: the
sections of the third multiple of the origin construct the plane cubic, and
the filtration controls the changes of Weierstrass coordinates. The precise
existing API and smallest missing actual-curve lemma are being identified
before adding any new source interface.

## Independent canonical-model obligation

The target comparison is stronger than either this presentation result or a
complex-point bijection. At every admissible principal level N, the independently
constructed canonical rational modular model must represent actual elliptic
schemes with intrinsic ordered full N-level structure, with canonical level
transitions corresponding to forgetting the marking. Natural representability
on both sides would then construct the finite generic comparisons by Yoneda.
The desired comparison cannot itself be supplied as a hypothesis of that
producer, and the independent model cannot be defined to be the integral
generic fibre.

`StandardModularLevelThreeGenericScheme` supplies the fixed rational scheme
and a complex-point uniformization; its documented scope excludes a full
canonical-model theorem. `CanonicalShimuraModelHecke.HeckeCompatibleModelTower`
is input data, not a construction. `ModularCurveCMReciprocity` supplies the
actual CM adelic quotient and multiplication geometry but does not supply the
Artin/reflex-norm reciprocity theorem. Thus the prescribed full Hecke action,
canonical arithmetic descent, and reciprocity remain additional mathematical
obligations after family classification.

`TargetMFromGenericTower.ofGenericLimit` correctly retains an independent full
generic object, compatible finite projections, their limit property, and
prescribed action equivariance as explicit input. No result above discharges
all those inputs. Healthy-regular extension remains a further geometric
obligation. Smooth finite-type geometry is imposed on finite quotients, while
the extension property belongs to the full inverse limit. M1 and Target M are
not complete.

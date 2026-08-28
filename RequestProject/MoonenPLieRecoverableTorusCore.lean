import RequestProject.Conditional.PLieRecoverableTorus

/-!
# Public core for AE.3 p-Lie-recoverable torus reconstruction

This is the clean public entry point for the elementary one-dimensional and
finite generated-family parts of Vasiu, Addenda and Errata §AE.3.

For one generator it derives unit separation from integer-character
nondivisibility, derives integral split-polynomial annihilation from a generic
character eigenbasis and injective lattice descent, constructs integral
Lagrange projectors and the weight decomposition, and recovers each occurring
integer character from its differential.

For a finite generating family it derives the elementary data generator by
generator from a common generic character basis, proves the polynomial
projectors commute, constructs orthogonal joint projectors indexed only by the
full occurring characters, proves their partition of unity, constructs the
common integral decomposition, and recovers every full occurring character
from all generator differentials.  Equality of represented faithful split
tori is reduced only to the exact standard theorem that equality of their
actual action-character functions on this decomposition determines equality.
-/

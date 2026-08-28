import RequestProject.Verified.SplitTorusCharacterKernel
import RequestProject.Conditional.DerivedCentreReductivity

/-!
# Moonen-facing derived-group and connected-centre core

This independent entry point formalizes the character-lattice heart and the
conditional group-scheme assembly of Vasiu Lemma 3.1.6, the proposed answer to
Moonen Problem 5.9.4.  It is deliberately separate from `MoonenTensorCore`.

The finite character-cokernel theorem is internal and verified.  The headline
lemma is proved relative to sharply named standard interfaces for
finite-flat diagonalizable kernels, central quotients, reductivity of the
quotient, properness and fibrewise closed immersion of the canonical map, and
minimality of schematic closure.  Thus Problem 5.9.4 is reduced to those named
standard group-scheme theorems; it is not claimed fully internally formalized.
-/

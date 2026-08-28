# Relative adjacent bridge audit

The order-two quotient `Q_i` acts naturally on the raw adjacent stage
`D_{i+1}` over the preceding raw stage `D_i`.  The desired adjacent theorem,
however, is relative to the section-selected factor `S_i` of `D_i`.

Consequently the correct relative algebra is the scalar extension

\[
E_i=S_i\otimes_{D_i}D_{i+1}.
\]

The quotient acts on the second tensor factor.  Its invariant algebra is `S_i`
by Reynolds base change, and compatible maps from `S_i` and `D_{i+1}` to the
local target induce a section `E_i → V`.

The independently selected factor `S_{i+1}` of `D_{i+1}` is not definitionally
the section-selected factor `F_i` of `E_i`.  In particular, this development
must not identify these types by definitional equality.  The missing bridge is
an algebra equivalence `F_i ≃ S_{i+1}`, obtained from the tensor-product
universal property, factor-selection uniqueness, and surjectivity of the two
factor projections.

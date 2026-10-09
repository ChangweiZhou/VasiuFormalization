# The actual universal abelian scheme

`StandardModularUniversalProjectiveCurve.universalAbelianScheme R` constructs an actual `AbelianSchemeCore` from the original universal projective curve over its coefficient scheme, for any commutative coefficient ring R.

The group operations are exactly the checked `projectiveCommGroupScheme` operations. Smoothness and properness come from the previously proved actual structure-map theorems. Geometric connectedness is proved for the actual pullback fibre over every algebraically closed field point, using the existing geometric-fibre theorem. No geometric or group-law hypothesis is requested from the caller.

The carrier, structure morphism and multiplication are identified with the original universal curve. `universalAbelianScheme_torsion` identifies its torsion group scheme with the existing intrinsic multiplication kernel for every natural n by definitional equality.

The new constructor passed on its first attempt: session83128, exit0,4.734 seconds. The required missing import artifacts were produced while reusing all existing binaries; no old mathematics was edited and no separate audit modules were run. The compiler log and source identity are retained under `verification/universal-abelian-scheme-20261009/`.

The actual level-three group basis and finite-flat rank-nine kernel remain available. General isogeny finiteness/flatness, further full-level moduli/towers, pairing compatibility and healthy-regular extension are subsequent obligations.

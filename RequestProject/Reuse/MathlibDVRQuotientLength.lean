/-
Copyright (c) 2020 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard

Extracted 2026-10-09 from Mathlib/RingTheory/DiscreteValuationRing/Basic.lean
at mathlib4 commit db584cd6d46c92f209a44c0f1c829460d327499d,
blob 70c655827665ef8489b94d7c4eca1fd74ca54f79.
Only the ideal-order classification and finite quotient length section is
ported to the project's existing Lean 4.28 Mathlib. Unavailable elaborator
options are omitted. See MathlibDVRLength/SOURCE.json and LICENSE.
-/
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length

set_option autoImplicit false

open Ideal IsLocalRing Submodule.IsPrincipal

namespace IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

variable (R)

end IsDiscreteValuationRing


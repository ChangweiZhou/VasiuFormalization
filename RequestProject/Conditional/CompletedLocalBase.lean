import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# The completed strictly henselian local base (new-prompt §5, issue 2)

The reviewer's issue 2: the verified base ring `R_i = (A_i)_{𝔮_i}` need **not** be
henselian or complete, so the henselian factor decomposition must **not** be
applied to it directly.  The factor decomposition belongs *after* base change to
the completed strictly henselian ring used in the source, namely
`R = W(k)[[x_1,…,x_d]]` with `k` (separably/algebraically) closed
(see `GST_LOCAL_BASE_AUDIT.md`).

This file records the precise *source-specific completed-local-base interface*
`GSTCompletedLocalBaseData` (new-prompt §5): it packages the standard output of
passing from the selected geometric point `R₀ = (A_i)_{𝔮_i}` to its completed
strictly henselian local ring `R`, together with the Witt-valued evaluation
`R →+* V` and the faithfully-flat comparison `R₀ →+* R`.

It records **only** the standard local-base data.  It contains no finite-cover
étaleness conclusion, no factor decomposition, and no Vasiu-specific dichotomy.

## References
* Passage to the completed strictly henselian local ring and
  `W(k)[[x_1,…,x_d]]`: see `GST_LOCAL_BASE_AUDIT.md` and the streamlined source
  §8; standard theory of complete regular local rings (Cohen structure theorem),
  henselianity of complete local rings, and faithful flatness of completion of a
  Noetherian local ring (Stacks Tag 00MC / 07NX).
-/

namespace VasiuICM.Conditional

/-- **New-prompt §5 (issue 2): the completed strictly henselian local base
interface.**

`R₀` is the selected localization `(A_i)_{𝔮_i}`; `R` is the completed geometric
local ring `W(k)[[x_1,…,x_d]]`; `V` is the target of the Witt-valued section.

The structure records:

* the base map `R₀ →+* R` and its faithful flatness (completion/descent);
* that `R` is a **strictly henselian** local ring (local, henselian, with
  separably closed residue field);
* the regular/UFD source properties of `R` (domain, Noetherian, UFD — the last
  encoding the regularity used for the height-one DVR fact);
* the Witt-valued evaluation `R →+* V` and its compatibility with the given
  localized section `R₀ →+* V`.

It asserts **no** étaleness, factor decomposition, or quadratic conclusion. -/
structure GSTCompletedLocalBaseData
    (R₀ R V : Type*) [CommRing R₀] [CommRing R] [CommRing V] where
  /-- The base map from the selected localization `R₀` into the completed local
  ring `R`. -/
  baseMap : R₀ →+* R
  /-- The Witt-valued evaluation of the completed local ring. -/
  evaluation : R →+* V
  /-- The given localized section `R₀ →+* V` that the evaluation refines. -/
  localizedSection : R₀ →+* V
  /-- `R` is a local ring. -/
  local_R : IsLocalRing R
  /-- `R` is henselian. -/
  henselian_R : HenselianLocalRing R
  /-- The residue field of `R` is separably closed: `R` is *strictly* henselian. -/
  residue_sepClosed_R :
    letI := local_R; IsSepClosed (IsLocalRing.ResidueField R)
  /-- `R` is an integral domain. -/
  domain_R : IsDomain R
  /-- `R` is Noetherian. -/
  noetherian_R : IsNoetherianRing R
  /-- `R` is a unique factorization domain.  For `W(k)[[x_1,…,x_d]]` this encodes
  the regularity used to obtain DVRs at height-one primes. -/
  ufd_R : UniqueFactorizationMonoid R
  /-- The base map is faithfully flat (the completion/descent property). -/
  faithfullyFlat : baseMap.FaithfullyFlat
  /-- Compatibility: the completed evaluation restricts along `baseMap` to the
  given localized section. -/
  compatibility : evaluation.comp baseMap = localizedSection

namespace GSTCompletedLocalBaseData

variable {R₀ R V : Type*} [CommRing R₀] [CommRing R] [CommRing V]

/-- **Long-run §3:** the completed-local-base interface supplies strict
henselianity: after installing its local-ring structure, the residue field is
separably closed and the ring is henselian. -/
theorem isStrictlyHenselian (Dbase : GSTCompletedLocalBaseData R₀ R V) :
    letI := Dbase.local_R
    HenselianLocalRing R ∧ IsSepClosed (IsLocalRing.ResidueField R) := by
  letI := Dbase.local_R
  exact ⟨Dbase.henselian_R, Dbase.residue_sepClosed_R⟩

/-- **Long-run §3:** the completed base map is faithfully flat. -/
theorem baseMap_faithfullyFlat (Dbase : GSTCompletedLocalBaseData R₀ R V) :
    Dbase.baseMap.FaithfullyFlat := Dbase.faithfullyFlat

/-- **Completed-local adapter:** the evaluation supplies the algebra structure
needed by factor-selecting sections.  No injectivity or `FaithfulSMul R V`
instance is constructed. -/
noncomputable def evaluationAlgebra (Dbase : GSTCompletedLocalBaseData R₀ R V) :
    Algebra R V := Dbase.evaluation.toAlgebra

/-- **Long-run §3:** evaluation on the completed base extends the original
localized section. -/
theorem evaluation_comp_baseMap (Dbase : GSTCompletedLocalBaseData R₀ R V) :
    Dbase.evaluation.comp Dbase.baseMap = Dbase.localizedSection := Dbase.compatibility

end GSTCompletedLocalBaseData

end VasiuICM.Conditional

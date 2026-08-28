import RequestProject.Conditional.AE3GlobalReductiveClosure

/-!
# Legacy combined Moonen Claim 5.9.2 / §4.3.7 endpoint

The proposition is no longer arbitrary caller-supplied data.  Prompt-4 audit,
however, separates its scopes: smooth/reductive effectivity belongs to
corrected AE.3 §4.3.6, while equality with a fraction-field contracted ideal is
the §4.3.7(3) auxiliary.  This combined proposition is retained as a proved
legacy interface and is not the final source-faithful Target-O endpoint.
-/

namespace VasiuICM

/-- **Legacy combined form of Moonen Claim 5.9.2.**  The third conjunct is the
separately classified §4.3.7(3) fraction-field closure auxiliary. -/
def MoonenClaim592Corrected (D : FiniteAffineAmalgamDiagram)
    (C : AE3CorrectedGlobalClosureData D) : Prop :=
  AE3CorrectedReductiveClosure D C

/-- **Moonen Claim 5.9.2 under corrected AE.3 hypotheses.**

Where the case evidence is used, accurately: *not* at this level.  An earlier
version of this proof opened with a three-way `cases` on `C.case` and, in each
branch, introduced that branch's evidence and immediately discarded it before
calling the same generic theorem.  That top-level split was decorative and has
been removed (Gate G5); `RequestProject/Audit/Claim592Erasure.lean` records the
erasure and the resulting dependency comparison.

The case evidence remains load-bearing one level down, and in the *statement*
rather than in this proof: `AE3CorrectedReductiveClosure D C` is defined in
terms of `C.overlapEvidence.compatible`, which is proved by
`AE3CorrectedOverlapEvidence.compatible` from the branch-specific evidence via
`compatible_of_easy` and `compatible_of_semisimple`.  Every object occurring in
the conclusion — the local descent data, the effectivized affine group, the
descent theorems and the closure data — is a function of that compatibility
proof, so no inhabitant of `AE3CorrectedGlobalClosureData` avoids supplying the
case evidence. -/
theorem moonen_claim_5_9_2_corrected
    (D : FiniteAffineAmalgamDiagram) (C : AE3CorrectedGlobalClosureData D) :
    MoonenClaim592Corrected D C :=
  ae3_corrected_reductiveClosure D C

end VasiuICM

#print axioms VasiuICM.moonen_claim_5_9_2_corrected

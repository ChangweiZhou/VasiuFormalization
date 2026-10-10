# Source-faithful interface correction, 2026-10-10

Three changed Lean sources passed focused checks. Source hashes and captured
successful receipts are in source-manifest.json. Fourteen unchanged missing
project artifacts were generated only because the changed sources required
them; existing Mathlib artifacts and accepted geometry were reused.

The public TargetMSourceFaithful module no longer imports the old TargetMSpine.
Its input has a full tower, independent full generic object, exact equivariant
identification and retained finite-transition quotient presentations. Full EP
comes from levelwise extension and the inverse-limit universal property.
Finite quotients carry smooth finite-type geometry. A separate transfer
interface retains their own generic identification and actual ambient map.
Finite extension is restricted to extensible pairs and still requires the
appropriate purity/healthy-cover descent theorem.

This is a conditional specification repair. It does not construct an actual
Shimura source input, identify the finite target normalization, prove the
remaining healthy-regular extension theorem, or complete M1/Target M.

The old public conversion is archived as exact source text, outside Lean's
import graph. Its public type/signature is intentionally replaced. A bounded
read of all nine Vasiu *Production* modules, the three AE3 target modules and
Main found no calls to that former API. No full repository rebuild was run.

The preserved-regression-guards manifest records the unchanged base-tree
blobs of the existing finite-EP and full-lfp counterexamples. Those accepted
theorems were not recompiled. The invalid arbitrary downward pro-etale EP
claim in Remark 3.2.3.1(6) is not used; this correction establishes no fatal
flaw in the main theorem.

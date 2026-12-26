# Roadmap step 6 — Va3 ch. 2–3 definitions and formal parts (started 2026-12-27)

Goal (roadmap): EP family, EEP, p-healthy, strongly smooth, general ICM; prove 3.2.1–3.2.12, 3.2.15, 3.3.2,
3.4.1, 3.4.5.1; no unrepresented ch. 2–3 item; no hypothesis fields except step 7 (Faltings purity).

Already in the repo: concrete healthy regular schemes (Conditional/HealthyRegularScheme: extensible opens,
normal/regular schemes, AbelianSchemeCore.ExtendsTo, IsHealthy, IsHealthyRegular, FaltingsHealthyTheorem as
the step-7 input); abstract test classes; HasExtensionProperty; 3.2.3 2),6) (FullPrimeToPSourceConclusion,
IsIntegralCanonicalModelOf); 3.2.3.3 base change (now with quotients, OPEN-10); 3.2.13; 3.2.14 (relative to
inputs); 3.2.15 finite-level integral part; 3.4.1 partial (relative normalization iso).

Order (each item: statement as in Va3, then proof or a named input):
 A. EP family (3.2.3 3)–5)): HasExtensionPropertyWrt P for a predicate P on test schemes; EEP (almost healthy
    normal, 3.2.1 4)), WEP (abstract very healthy regular, 3.2.1 8), 3.2.2.3 3)), SEP (regular formally smooth
    over a DVR ext. of the same e), QEP, LEP, QEEP; formal parts of 3.2.3.1: 4) EP ⇒ QEP, LEP; 5') etc.
 B. 3.2.3.1 2): a DVR of mixed characteristic is a healthy regular scheme (dimension 1: the only extensible open
    is everything); quotients of a normal model with EP are separated (valuative criterion; needs DVR-only
    criterion for finite type over a noetherian base — check Mathlib).
 C. 3.4.8 strongly smooth / normal, quasi-; 2.11 "smooth for (G,X)" on the full-model side; 3.5.1 extended ICM.
 D. 3.2.10 special quadruple (definition); 3.2.11 existence (maximal tori with special h: input or proof).
 E. 3.2.16 products of ICMs (uses base change OPEN-10 and finite-group quotients for non-product levels).
 F. 3.3.1–3.3.3 complex points, transitivity on π₀ ([De1 2.5] + [MS 3.4]): inputs from the boundary.
 G. 3.4.1 remainder (normal tower, Nagata/excellence input), 3.4.5.1.
Status lines are appended below as items finish.

# Audit of the section versus completed normalization

This audit uses only `GST_src/ST.tex`, `Vasiu_integral_models_streamlined.tex`, and `GST_LOCAL_BASE_AUDIT.md`.  It distinguishes statements found directly in those texts from the reconstruction used by this formalization.  No thesis OCR is used.

## Conclusions

1. **Is the source’s completed adjacent algebra itself normal?**

   **Not as a direct statement of `GST_src/ST.tex`.**  That source identifies the complete deformation base and uses normalizations in its geometric arguments, but it does not state the precise commutative-algebra assertion that the tensor algebra
   `Ĉ = R ⊗_{R₀} C` is normal.  The streamlined reconstruction treats the local cover through its normalization and invokes purity; it likewise does not justify, as written, the blanket assertion that an arbitrary completed tensor product is normal.  Normality of `Ĉ` therefore has to be supplied by the standard excellent-completion theorem with its actual hypotheses (in particular, `C` must arise from a finite normal semilocal algebra and the relevant completion/base-change theorem must apply).

2. **Is it the completion of a normal finite semilocal algebra?**

   **This is the intended reconstruction, not an explicit theorem in `ST.tex`.**  The finite cover is normalized at finite level, then localized/semilocalized over the chosen point, and completed.  Under the standard excellence hypotheses this gives a finite product of normal complete local rings.  `GST_LOCAL_BASE_AUDIT.md` already separates the finite base-changed algebra from an individual upper-prime localization.

3. **Is excellence being used to preserve normality under completion?**

   **Yes in the required standard reconstruction.**  Completion does not preserve normality without hypotheses.  The precise input is that the finite semilocal algebra being completed is excellent (or has geometrically normal formal fibres in the applicable form), so its completion is normal.  This use of excellence is standard commutative algebra; it is not stated as a standalone result in `ST.tex`.

4. **Does the source normalize before completion, after completion, or not at all?**

   The source-level geometry uses normalization of the finite cover.  The source files inspected do **not** give a single explicit formula asserting “normalize the tensor product after completion.”  The source-faithful order for preserving the point is: normalize the finite cover at finite level, localize/semilocalize at the point, and then complete; excellence preserves normality.  Introducing
   `integralClosure R (FractionRing R ⊗[R] Ĉ)` is a useful canonical comparison object, but is a formal reconstruction rather than the object on which the source originally defines the point.

5. **Where exactly is the map to `V` defined?**

   It is defined from the chosen geometric/Witt-valued point (the canonical Witt lift in the direct source, and the chosen lift/section in the streamlined reconstruction).  Algebraically, the maps on the completed base and on the finite-level cover agree over the pre-completion base; their tensor universal property gives
   `R ⊗_{R₀} C → V`.

6. **Is the map to `V` defined on the completed tensor algebra or on a separately normalized algebra?**

   It is naturally defined on the **completed tensor algebra** by the tensor-product universal property.  It is not obtained by first passing to
   `FractionRing R ⊗[R] Ĉ` and then restricting from a separately constructed integral closure.  If `Ĉ` is identified with the canonical integral closure using excellence and a total-quotient comparison, the map can be transported across that equivalence, but that is subsequent transport, not its construction.

7. **Does the source require an extension theorem for maps to normal valuation rings?**

   **No.**  In particular, no extension from `Frac(R)` is available merely from `R → V`: the map can have nonzero kernel.  The section must be retained at tensor level.  An extension theorem to a normal valuation ring is neither stated in the inspected source nor needed by the source-faithful construction.

## Direct statements versus reconstruction

### Directly supported by `GST_src/ST.tex`

* the complete local deformation base `W(k)[[x₁,…,x_d]]` for algebraically closed `k`;
* canonical Witt lifts and maps associated to those lifts;
* work over complete local rings and finite DVR extensions of `W(k)`.

### Directly supported by the streamlined reconstruction

* completion at a geometric point of the special fibre;
* the full completed local ring, rather than only a DVR localization, is the local arena;
* normalization and purity are used for the finite cover.

### Standard reconstruction needed for Lean

* the finite normal semilocal algebra is excellent;
* its completion is a finite product of normal complete local rings;
* this completed algebra is the same tensor-level algebra carrying the compatible map to `V` (under the appropriate finite-presentation/completion hypotheses);
* comparison with a canonical integral closure additionally needs an honest total-quotient/generic-algebra hypothesis.

## Formalization directive

The map retained in Lean is `completedBaseChangeSection`, constructed directly on `CompletedBaseChange R₀ R C`.  Normality must be proved or supplied for that completed algebra using the exact excellence hypotheses.  The formalization must not manufacture a map from the canonical fraction-field normalization to `V`.

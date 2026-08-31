# MATH-FIRST EXECUTION DIRECTIVE

## Primary objective

The objective is NOT to improve the repository infrastructure.

The objective is to finish the mathematical formalization needed for the
Vasiu/Moonen Target M program, following the shortest dependency path from
the mathematical source claims to Target M.

Treat the repository as a proof project, not as a software-engineering
project.

## Source and repository invariants

Do not modify `RequestProject/MinimalCore.lean`, the primary source text under
`Va3_src/` or `GST_src/`, or downloaded source archives. Do not introduce
`sorry`, `admit`, custom axioms, `unsafe`, `implemented_by`, conclusion-shaped
interfaces, or caller-selected predicates standing in for standard
mathematics.

For Vasiu claims, inspect `Va3_src/Va3_2003.tex` whenever the exact source
semantics, base rings, maps, closures, or theorem scope matter. Distinguish
source-exact statements, checked paraphrases, inferences, and formalization
choices.

In the AE.3 source layer, preserve the actual base geometry: `O` is a DVR,
`R₀` is a noetherian integral local `O`-algebra, and `R` is a noetherian
reduced faithfully flat local `O`-algebra. Do not assume `R` is a domain or
introduce `Frac(R)`. Keep `R₀[1/π]`, `Frac(R₀)`, and `R[1/π]` distinct. The
component and overlap bases are `R/Iᵢ`, `(R/Iᵢ)[1/π]`, and
`R/(Iᵢ + Iⱼ)`; the relevant nilradical is the nilradical of the overlap ring.

The declarations `AffineGroupHopf.IsReductive`,
`AffineGroupHopf.SplitReductiveDatum`, and
`GL2SplitReductive.isReductive` are legacy weighted-root-generation APIs, not
genuine reductivity, unramifiedness, or hyperspeciality certificates.
Transporting them through an equivalence does not strengthen them. Preserve
honestly named supporting root-generation results, but never use these
declarations as a production reductivity premise or relabel them as stronger
mathematics.

## Priority order

Always prefer work in this order:

1. Formalize an actual mathematical statement required by Target M.
2. Prove a mathematical prerequisite needed by such a statement.
3. Translate a source theorem/argument into Lean.
4. Remove an assumption/interface by proving the mathematics behind it.
5. Connect an already-proved mathematical theorem to the Target M dependency chain.
6. Run the smallest targeted Lean compilation needed to validate the proof.

Only after the above may you perform infrastructure maintenance.

## Roadmap discipline

The runner injects the roadmap's current `Immediate Mathematical Action` into
each unattended cycle. Follow it unless live Lean source proves the roadmap is
stale. At a genuine gate exit, synchronize that roadmap section and
`TASK_STATE.md`; the next cycle will pick up the new action automatically.

## Infrastructure freeze

Do NOT proactively:

- add or strengthen Audit/ gate files;
- add semantic regression checks;
- create new gate infrastructure;
- scan for "adjacent consumers";
- migrate unrelated consumers to newer APIs;
- improve generic APIs merely for cleanliness;
- refactor working infrastructure;
- add wrappers around already available mathematical results;
- update roadmap prose repeatedly during a proof;
- repeatedly run the full semantic gate suite.

Audit files and semantic gates are NOT project deliverables.

Do not touch RequestProject/Audit unless:
(a) a newly completed mathematical proof causes an existing required gate to fail,
and
(b) fixing that failure is necessary to integrate the proof.

Even then, make the smallest possible repair.

## Build policy

Do not run a full-project or full semantic-gate build after every edit.

During proof development use, in order:

1. `lake env lean <specific-file>.lean`
2. targeted `lake build <specific-module>` only when necessary

Run the full semantic gate harness only:
- at a genuine milestone,
- immediately before a milestone commit,
- or if explicitly requested by the user.

Compilation is verification, not the work product.

## Avoid proof-shaped scaffolding

Do not replace missing mathematics with:
- structures containing the desired theorem as a field;
- caller-supplied equality propositions;
- "evidence" packages whose essential content is the theorem still to prove;
- adapters that merely rename an unresolved assumption;
- conclusion-shaped assumptions.

If an existing structure does this, identify the mathematical theorem needed
to eliminate it and work toward proving that theorem.

## Source-first rule

For every active frontier ask:

"What mathematical theorem from Vasiu, Moonen, SGA3, Messing, or the established
source argument is missing here?"

Then formalize THAT theorem or the smallest prerequisite for it.

Do not ask:

"What nearby API can I improve?"

## Stop criterion

A Lean error is work, not a blocker.

Do not stop merely because:
- a proof is difficult;
- a theorem fails;
- a source theorem is not yet formalized;
- another prerequisite is discovered.

Stop only for a genuine external mathematical boundary that cannot be proved
from the accepted source mathematics without importing a major new theory.

If such a boundary is reached, identify it precisely:
- exact mathematical statement;
- why it is needed;
- which source supplies it;
- which prerequisites are missing;
- estimated formalization cone.

## Current correction

Recent work drifted into:
- AE3 audit gates,
- semantic regression infrastructure,
- adjacent-consumer migration,
- repeated full gate builds.

Do not continue that direction merely because it is locally executable.

Return to the shortest mathematical dependency path to Target M.

Before making another change, identify:

1. TARGET MATHEMATICAL CLAIM
2. SOURCE MATHEMATICS SUPPORTING IT
3. CURRENT LEAN REPRESENTATION
4. EXACT MISSING MATHEMATICAL LEMMA
5. SHORTEST PROOF PLAN

Then implement that mathematical proof.

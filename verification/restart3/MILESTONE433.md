# M433 — Split-torus base-change blocker repaired under fixed limits

The complete original Concrete.SplitTorusBaseChange module now checks in 41.13s at 200000 heartbeats, 20000 synthesis heartbeats, 180s and 6500MB. Every original public declaration and pure-tensor readback is retained. The actual tensor and split-torus bialgebra equivalences use only standard axioms.

The repair adds the exact named MonoidAlgebra import, typed simp lemmas for the original generator calculations, and direct actual pure-tensor comultiplication/counit proofs. Double tensor induction and linear extensionality avoid expanding semiring-instance projection diamonds in a generic algebra-map conversion. The final bialgebra equivalence is built directly at the original concrete types. No conclusion, extra geometric assumption or higher resource cap is introduced. Only three new public direct-linear lemmas are added; abandoned experimental bridge candidates and diagnostic logs are excluded.

Exact original legacy-cap bytes and the two-stage provenance (original → lowered source → checked clean proof repair) are retained. Historical pending provenance is superseded by this successful receipt, not erased. This unblocks the required P0 dependency; the actual boundary/live-consumer migration and source/tower/healthy-regular obligations remain unfinished.

Locally checked/frozen only, publication pending approval. No compiled artifacts or failed candidates included.

# Level-nine data generation (iteration 2, track B)

Reproduces the literal data of `RequestProject/Vasiu/StandardModularLevelNine{Data,ChecksP,ChecksQ}.lean`.
Not run by any build; the Lean files are self-contained and kernel-check every identity.

Requirements: PARI/GP (e.g. `pip install cypari`), Python 3.

1. `tri.gp` … `triQ2.gp`: trisection polynomial of `T` / `Q₀`, Lagrange resolvents over the
   Galois group `E[3]`, Kummer generators and the coordinates of `P`, `Q` in the Kummer basis.
2. `dumpT.gp`, `dumpQ.gp`, `dump2T.gp`, `dump2Q.gp`: scaled (`λ = 27 c e`) integral normal
   forms, written to `data*.txt`.
3. `verify2.py`: re-checks every identity in exact arithmetic (`nf.py` mirrors the Lean
   `KummerNormalForm` operations).
4. `gen_lean_all.py`: emits the three Lean files.

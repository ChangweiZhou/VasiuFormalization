import Lean
import RequestProject.Reuse.WittFiniteTargetWeakOriginalNativeMorphismLift

run_cmd do
  let env ← Lean.getEnv
  for suffix in #["VasiuICM.nativeLift_private_canonicalSubring_commSemiring_coherence", "VasiuICM.nativeLift_private_canonicalSubring_ring_coherence"] do
    let mut count := 0
    for (n, ci) in env.constants do
      if n.toString.startsWith "_private.RequestProject.Reuse.WittFiniteTargetWeakOriginalNativeMorphismLift." && n.toString.endsWith suffix then
        count := count + 1
        let tagged := Lean.defeqAttr.hasTag env n
        Lean.logInfo m!"PRIVATE_ALIAS name={n}; defeq={tagged}; universes={ci.levelParams}"
        unless tagged do throwError "Missing imported private defeq tag"
        let axioms ← Lean.collectAxioms n
        Lean.logInfo m!"PRIVATE_ALIAS_AXIOMS {axioms}"
    unless count == 1 do throwError m!"Expected exactly one alias for {suffix}, found {count}"
  Lean.logInfo "PRIVATE_ALIAS_COUNT_VERIFIED=2"

# Autonomous execution contract

The overall assignment is to advance and finish the formalization project
according to the established roadmap.

A failed Lean proof, broken theorem, type mismatch, coercion problem,
rewrite failure, missing lemma, or currently non-building frontier is WORK,
not a blocker.

DO NOT END THE TURN merely because:
- a theorem currently fails to compile;
- an attempted proof failed;
- the current HEAD does not build;
- a scratch approach failed;
- a useful intermediate lemma was proved;
- a phase was completed;
- you have a progress summary;
- you identified the next task;
- the worktree was restored;
- a terminal command yielded or needed polling.

When an attempted route fails:
1. inspect the full Lean diagnostic;
2. inspect definitions/types/source lemmas;
3. reduce to a minimal scratch theorem if useful;
4. try another proof architecture;
5. preserve validated improvements;
6. update TASK_STATE.md;
7. immediately continue with the next concrete attempt.

A mathematical blocker means there is no available proof route without a
specific missing mathematical theorem/assumption that cannot presently be
derived.

A compiler error is NOT a mathematical blocker.

A tool inconvenience is NOT a mathematical blocker if another execution
method exists.

Do not send a final response while:
- the project objective remains unfinished, AND
- there is a concrete executable next action that does not require user input.

Before any final response, explicitly test:

  OBJECTIVE_COMPLETE?
  USER_INPUT_ACTUALLY_REQUIRED?
  NO_EXECUTABLE_NEXT_ACTION?

If all three answers are NO, continue working instead of replying.

For long Lean jobs, use persistent/background execution when appropriate and
poll until an actual exit status is available.

At session start:
- read AGENTS.md;
- read MATH_FIRST_DIRECTIVE.md;
- read TASK_STATE.md;
- read this file;
- inspect git status and recent commits.

Resume from the highest-priority unfinished dependency-closed frontier.
Do not redo completed work.

# Contributions and review

Nathan M. Nichols is the contributor to [Hexagon 2612.10019v1](https://hexagonmath.org/abs/2612.10019v1).
The publication record gives the disclosure for that version. The Palomar
comparison has its own scope and review notes in [formalization.yaml](../lean/formalization.yaml).

## Mathematical sources

* The definition, conjectures and observations are credited in the
  manuscript and linked to the original [A306211 entry](https://oeis.org/A306211),
  Sloane's note and related OEIS entries. No OEIS program is used as a proof.
* The stack invariant, last-letter theorem, finite differences and initial
  analysis originate in the author's `proj-oeis` project. The relevant
  project files are `research/A306211.lean`, `research/run-length-proof.pdf`
  and `research/runs.py` at `6870efa80275d69b3c1c4cc7668a0aeb5ec98495`.
  The original Lean argument is adapted in `lean/Paper/Stack.lean`.
  The shared concatenation tree in `observations.py` adapts `runs.py`.
* The work on the full growth spectra, refined frequencies, positions and
  even counts continues the investigations in `notes/A306211` at
  `7fcb3d6ddbf78db933051758728b83e24e7291aa` of that project. The
  paper includes self-contained arguments. The working files are not
  required to compile the manuscript or run any of its checks.

## Tools

OpenAI Codex assisted with the research, including the mathematical
arguments and derivation of the growing-window threshold. It wrote the
TeX manuscript, extended and checked the Lean proofs, prepared the
reproducible calculations and figures, and ran the checks. The earlier
project also used Codex. Lean and mathlib check the formal statements.
Python computes the plots and independent numerical comparisons.

## Scope of review

The formal and computational coverage is in `publication.toml`. The
formal results assume the definitions and pinned dependencies in this
repository. The audit prints the exact statement and axioms for each
listed declaration. The growth and peak constants have certified rational
bounds. The algorithm for the finite window counts is verified, and
the Python figures use a second calculation based on shared subwords.
The arithmetic cost interpretation, plots, reported percentages in
Section 8, historical attribution and correspondence between mathematical
prose and Lean require separate review.

Before a new deposit the contributor should confirm the byline and
rights, review the mathematics and references, and complete the
version-specific license, authorship, human understanding and confirmation
fields in `publication.toml`. A successful build records no such decision.

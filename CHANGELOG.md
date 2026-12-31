# Version history

## Unreleased

* Used the same count notation for all five symbols in the text and
  figures. The introduction distinguishes generations, prefixes and
  rows of the stack.
* Tabulated the six growth constants and named the Gaussian centers
  and widths. Explained how the binomial mean and variance determine
  them and why the percentage of fives peaks slightly later.
* Defined the stack in the introduction and worked through the
  correction to the count of fives at generation 14. Added tables
  showing Pascal's rule and the first extra row of ones.
* Restored the plot of the percentage of fives by generation
  and the comparison of two peaks with their Gaussian limit from
  *Why the sixth symbol never appears*. The peak comparison uses the
  displacement defined in Section 4.
* Prepared a Palomar comparison for selected results. The independent
  statement file and solution imports stay outside the release archives.
* Added module headers to the two command-line programs and moved the
  unchanged Apache 2.0 license to the repository root.

## [Hexagon 2612.10019v1](https://hexagonmath.org/abs/2612.10019v1) · 2026-12-28

* Proved the five-letter alphabet of A306211 and the complete last-letter
  pattern of A306333, including the early generations.
* Derived exact counts and a generating function for fives. Added a
  verified streaming counter for all five letters.
* Determined the Gaussian profiles, growth spectra, distribution of
  positions and asymptotics of twos and fours.
* Proved the sharp window-length criterion, its transition profile
  and the counterexample when monotonicity is dropped.
* Added a verified counter for windows containing a five. The stack
  retains gap summaries and uses the same join rules as the proof.
* Certified the displayed growth and peak constants with rational
  enclosures and proved the bit length estimate for the counter output.
* Added a Lean 4.36.0 proof inventory for the numbered results, exact
  comparisons with the Python stream and two reproducible vector figures.

The 61 files under `anc/lean/` in the [published source tree](https://hexagonmath.org/api/v1/works/2612.10019v1/source)
match the Lean project at [a5cd75f](https://github.com/nate-math/paper-a306211/tree/a5cd75f1cfc0c1910ceed81dba698515939542f9/lean).

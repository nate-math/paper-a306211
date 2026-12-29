# Verification and reproduction

## Check the proofs

Use Python 3.11 or later with git and elan. The toolchain is Lean 4.36.0,
with mathlib pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
The lock file pins all transitive dependencies. The first build downloads
dependencies, with no need for access to the research repository.

From a repository checkout run

```sh
python3 verification/verify.py --cache
```

In the standard Hexagon archive run `(cd anc/lean && lake build Paper)`.
In the standalone proof archive run `python3 verify.py --cache` from
its root. In the supplemental full source archive run `python3 anc/verify.py --cache`.
The script fetches just the imported mathlib cache, runs `lake build Paper`
and asks Lean for the types and axiom dependencies of the inventory.
It also runs both command-line programs for generation 65. In both supplemental
archives it compares the output to `coverage.json`. The only allowed
axioms are `propext`, `Classical.choice` and `Quot.sound`. A missing name,
an extra axiom or a changed statement fails the check. The archive
comparison expects the pinned toolchain's default pretty-printer.

After the first build, omit `--cache`. Add `--replay` to run
`leanchecker` on every proof module, one at a time. This rechecks each
module's constants against its imported environment. The final
`leanchecker --fresh Paper.Opening` also replays the standard library
and the alphabet proof from an empty environment. The full replay takes
longer than the usual audit. The default is two Lean threads. Set
`LEAN_NUM_THREADS=1` if working with limited memory.

To check the core in isolation, from the directory containing `lean/` run

```sh
(cd lean && lean -DwarningAsError=true Paper/Stack.lean)
```

With [math-publish](https://github.com/nate-math/math-publish/tree/c11721f3e5615033cdbfda66a9740bd6b7a251d7)
installed in a repository checkout, `make verify` writes
`build/coverage.json` and `build/lean-audit.txt`, then checks the axiom
list. `make replay` performs the longer check. The import index
`lean/Paper.lean` brings all declarations into scope.

## Read the formal statements

The namespace is `RunAppend`. The first word is `W 1`. We set `W 0 = []`
and define `term i` for positive, one-based positions. `limit_value`
relates this definition to every sufficiently long generation. The
sequence `L` gives lengths, `countAt i n` counts letters in a generation,
and `counts i N` counts them in an arbitrary prefix. In the frequency
theorems `loc N` is the least generation of length at least `N`.
The paper's $r$, $\phi^2$, $K(n)$ and $a_k$ correspond to `ρ`, `τ`,
`epoch n` and `birth k`.

| Paper | Entry points under `lean/Paper/` |
| --- | --- |
| 1–2. Definition, alphabet, endings and joins | `Stack`, `Opening`, `Corr`, `Clock` |
| 3. Counts, lengths and generating series | `Pascal`, `Exact`, `Even`, `EvenSize`, `Stream`, `Series`, `Counter`, `Bits` |
| 4. Weighted local limit and profiles | `Gold`, `Stirling`, `Tails`, `Local`, `Profile` |
| 5. Spectra, local ratios and their transition | `Limits`, `Curve`, `Partial`, `Exponent`, `Growth`, `Ratios`, `Switch`, `LogEnclosures`, `Numbers` |
| 6. Position laws and prefix frequencies | `Prefix`, `Marks`, `Balance`, `Split`, `Singular`, `Positions`, `Uniform`, `Frequencies`, `PeakValue` |
| 7. Coded Fibonacci word and finite windows | `Edits`, `PairStep`, `FibLaw`, `Transport`, `Variation` |
| 8. Growing windows and sharpness | `Passage`, `Avoid`, `WindowBounds`, `Width`, `WindowFit`, `Transition`, `Threshold`, `Sporadic`, `Gaps`, `GapStack`, `GapStarts`, `GapLaw` |
| 9. Refined counts and positions of even letters | `ClockNear`, `EvenPrefix`, `FourPosition` |

There are 25 numbered results and four supporting entries in the checked
inventory. It records 174 distinct declarations with their exact Lean
types, including the block existence lemma used by the [Palomar comparison](../README.md#palomar). For example, `window_transition` bounds the maximum of two
one-sided errors. The event of seeing a five has zero probability under
the coded Fibonacci law, so its empirical probability is at most the
total variation distance. The single maximum therefore controls both
absolute errors in Theorem 8.1. The statement `window_threshold` includes
monotonicity, and `sporadic_windows` exhibits the failure of the converse
without it. Assumptions on indices, limits and ranges are visible in the
printed types. The figures and the arithmetic cost interpretation are
recorded separately.

The `*_tight` declarations enclose the real constants with rationals.
For example, `sharp_tight` proves $0.5188654506 < C < 0.5188654508$
for the upper endpoint in Theorem 6.3. The checks use a logarithm
series, a Taylor remainder for the exponential and a bound on the
integral of that remainder. They require no floating-point computation.

## Compare the paper with Lean

After `make release`, run `make review` (pdfLaTeX with `preview.sty`
and Poppler utilities). Open `build/proof-guide.html` locally in a
browser. The file includes a typeset excerpt for every numbered result,
the corresponding Lean types and axiom reports, and links to lines of
the exact source revision. Search by result title or declaration name.
Select **Enlarge** to inspect a formula and **Expand all** to see every
type associated with a result. Only the source links require internet
access and permission to read the repository.

## Compute counts

In the repository or either archive, from the directory containing
`lean/`, after building the project, run

```sh
(cd lean && lake env lean --run Histograms.lean 65 65)
```

The output is one line with the generation, length and counts in order.

```text
65 10228800161220 7234809810295 68255 2374506729089 159640 619483393941
```

`Streaming.histogram_correct` is a universal equality with the defining
words. `Streaming.generation_65` uses kernel reduction of the verified
counter for this specific evaluation. `Streaming.resources` bounds the
number of integer fields in the retained state and the number of row
updates. It does not model the runtime cost of arbitrary-precision
arithmetic or of printing the results.

In the repository, `make compare` compares all six integer outputs for
each generation through 16,384. It uses literal run enumeration for
1–20 and the Python stream for 12–16,384. The two streams implement the
same proven recurrences in different languages. For an independent
comparison based on the original operation, run

```sh
python3 paper/anc/counts.py
python3 paper/anc/observations.py
```

In a source archive replace `paper/anc/` by `anc/`. Both programs use
only the standard library and read no external data. Use normal Python
execution with assertions enabled. The first script prints the constants
and generations 12–20. The second checks a shared concatenation tree
against literal words through generation 20, the run yielding the first
five, and the exact histograms from the stream at 15 generations.
For $k=4,\ldots,8$ and target displacements $-1,0,1$ it rounds the
generation to the nearest integer and computes four window probabilities
from histograms of gaps. For $n=937$ the values at widths 47 and
4,870,847 round to 0.27243 and 0.87076. The corresponding limiting
predictions round to 0.36714 and 0.86801.

## Check the finite window probabilities

From `lean/`, run

```sh
lake build windowCounts
.lake/build/bin/windowCounts 937 47 4870847
```

The columns are generation, width, number of valid starts and number
of starts whose windows contain a five. One can supply several widths.
The program also works with `lake env lean --run Windows.lean` followed
by the same arguments. It needs only the Lean standard library and
the accompanying stack files. The full theorem connecting the executable
with the real probability in Section 8 uses mathlib.

The stack in Proposition 8.3 retains an outside gap at each end and
one internal count, or just the length if the row contains no five.
`Gaps.gap_sum` verifies the exact sum over gaps. `Gaps.count_correct`
proves equality with a scan at every start. For width zero,
`Gaps.count_zero` gives the number of letters plus one, which the
command uses to recover the denominator. `Gaps.hits_probability`
proves the ratio is $V_{L_n,s}$ for $1 \le s \le L_n$.

Run `make windows` in the repository to compare integer numerators
and denominators with direct scans through generation 20 and the
independent Python calculation at every finite point in Figure 4.
The test covers 730 direct counts and 1,351 cases on the shared tree.
The latter include all 1,299 plotted pairs, the 60 observations at 15
sampled generations and the rounding of the two reported percentages. The larger numerical
outputs are computed by executing the programs. The example at
$(n,s)=(65,47)$ is checked directly by the kernel in `Gaps.example_65`.

## Rebuild the figures and paper

The plots use Python 3.13 and Matplotlib 3.11.2. The vector PDFs are
committed. To reproduce them without changing the working files run

```sh
uv run --no-project --python 3.13 --with matplotlib==3.11.2 python paper/anc/plots.py build/figures
cmp paper/frequency.pdf build/figures/frequency.pdf
cmp paper/growth.pdf build/figures/growth.pdf
cmp paper/peaks.pdf build/figures/peaks.pdf
cmp paper/crossover.pdf build/figures/crossover.pdf
```

`make figures` writes to `paper/`. Different library or font versions can
change PDF bytes. The figures appear in this order.

1. The fraction of fives at generations 90–4,200. The caption uses the
   exact ratios at generations 125, 350 and 476, rounded for display.
2. Integer counts at generations 200–16,384, two doubling cycles and
   three limiting distribution functions.
3. The rescaled counts for $k=6,10$ against the Gaussian limit in
   Theorem 4.1. The horizontal coordinate is the paper's displacement
   $y=(n-cm-k-3)/(\sigma\sqrt m)$, with $m=2^k$.
4. The probability of seeing a five at the two central generations 124
   and 937 compared with the limiting curve, and the dependence on
   position in a peak.

`make release` requires a clean Git commit. It runs the declaration
checks and generates the two stock source archives. The supplemental
bundler checks the source commit and hashes, uses sorted names and
fixed ZIP timestamps, and adds the pinned Lean sources and inventory.
The output `build/bundles.json` identifies the PDF and both supplemental
archives. To test the full download, extract `build/hexagon-lean.zip`
into an empty directory, run `pdflatex -no-shell-escape main.tex` until
references stabilize and run `python3 anc/verify.py --cache`.

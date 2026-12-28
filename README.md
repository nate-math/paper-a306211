# Growth and frequencies of the five symbols in OEIS A306211

Nathan M. Nichols · [Hexagon 2612.10019v1](https://hexagonmath.org/abs/2612.10019v1) · Lean 4 proofs

Start with $W_1=1$. Append the list of lengths of all maximal constant
runs of $W_n$ to form $W_{n+1}$. Does a 6 ever appear?
[The paper](paper/main.tex) proves that the letters of
[OEIS A306211](https://oeis.org/A306211) are exactly 1 through 5.
They first occur at positions 1, 3, 37, 60 and 255, and each occurs
infinitely often. The [alphabet proof](lean/Paper/Stack.lean) uses only
Lean and its standard library.

## Results

* With $\phi=(1+\sqrt5)/2$ and $\alpha=\log_2\phi$, the length has order
  $\phi^n/n^\alpha$. The limit points of $n^\alpha |W_n|/\phi^n$ form
  the interval $[A,\phi A]$ with $A=2\phi(1+\phi^2)^\alpha/\sqrt5$.
* At generation 65 the exact number of fives is 619,483,393,941,
  about 6.06% of the word. That generation lies near a peak. The five
  limiting frequencies are $(1-1/(2\phi),0,1/(2\phi),0,0)$.
  For the number $F_n$ of fives, the limit points of $F_n^{1/n}$
  fill an interval from about 1.547425 to $\phi$.
* The positions of fives have a uniform limiting distribution near
  the peaks. At other phases the limiting distribution can be singular
  with full support. The paper also gives prefix expansions for the
  even symbols and the asymptotic position of the $j$-th four.
* The overlapping windows have the same limiting frequencies as the
  Fibonacci word coded by $0\mapsto13$, $1\mapsto11$. For nondecreasing
  lengths $1\le s(N)\le N$, convergence in total variation holds
  exactly when $\log s=o(\sqrt{\log N})$. Theorem 8.1 gives the
  transition profile. Corollary 8.2 includes a counterexample without
  monotonicity.

## Start here

Use Python 3.11 or later, [elan](https://github.com/leanprover/elan)
and git. The [Lean project](lean/Paper.lean) pins Lean 4.36.0 and
mathlib. For the full build and declaration audit, from the repository
root run

```sh
python3 verification/verify.py --cache
(cd lean && lake env lean --run Histograms.lean 65 65)
```

The executable [counter](lean/Paper/Counter.lean) prints the generation,
length and symbol counts. The theorem `RunAppend.Streaming.histogram_correct`
relates this implementation to the original word recursion for every
generation. The [window counter](lean/Windows.lean) computes the exact
number of windows containing a five, with its own proof of correctness.
The independent [Python programs](paper/anc/) reproduce
the figures and compare with exact run transforms on a shared tree.

[Verification and reproduction](verification/README.md) maps the paper
to Lean files, describes the check on axiom dependencies and lists the
commands for recomputing the figures. [The claim list](publication.toml)
separates formal results, written cost estimates and numerical illustrations.
The Lean check covers the stated formal propositions. It takes mathematical
review to check that the prose expresses them correctly.

Pull requests and pushes to `main` check the source list and claim metadata
and compile the PDF.
A push to `main` also runs Lean if it changes files under `lean/`, Python or
shell scripts under `verification/`, or the Lean settings, formal
declarations, proof status or assumptions in `publication.toml`. Edits to the
abstract or manuscript alone skip Lean.
To run Lean on any branch, select **Actions → Check publications → Run workflow**
and choose the branch.

## Palomar

The [statement file](lean/Challenge.lean) imports only Mathlib.
[Solution.lean](lean/Solution.lean) imports the original proofs. Comparator
checks [16 declarations](lean/comparator.json) against the statements.

| Paper | Scope of the comparison |
| --- | --- |
| Theorems 1.1 and 1.2 | Alphabet, recurrence, first positions, joins and generation endings |
| Theorem 5.1 | Growth bounds, the full interval of limit points and the length ratio |
| Theorem 6.3 | The five ordinary limiting frequencies on arbitrary prefixes |
| Section 7 | Existence of a sufficiently long block and the coded Fibonacci limit law |
| Corollary 8.2 | Sufficiency for arbitrary schedules and equivalence for nondecreasing ones |

The deliberate `sorry` placeholders in the statement file specify the
obligations. The two comparison modules are excluded from all release
archives. The original proof modules remain in the Lean packages.

With the [pinned math-publish version](#build-and-deposit) installed, run
`make palomar` at a clean commit for the GitHub URL, exact SHA and paths.
Use `math-publish palomar check --compare` to run Lake Comparator as well
on a host that supports Bubblewrap. Both commands leave submission to you.

Review [formalization.yaml](lean/formalization.yaml), especially the source
credit, automation and scope. Once the chosen commit is public, use the
[Palomar form](https://submit.palomar-registry.org/) with the following paths.

| Field | Value |
| --- | --- |
| Project directory | `lean` |
| Comparator configuration | `lean/comparator.json` |
| Formalization metadata | `lean/formalization.yaml` |

Keep the private status link. After verification and review, registration
is a separate decision. Once registered, use the versioned Palomar entry
URL for the formalization link on [Hexagon](https://hexagonmath.org/abs/2612.10019).
Also record it in `hexagon.formalizations` and the proof commit in
[the version history](CHANGELOG.md).

## Build and deposit

A quick print build needs pdfLaTeX and latexmk.

```sh
mkdir -p build
(cd paper && latexmk -pdf -outdir=../build main.tex)
```

For packaged releases install
[math-publish](https://github.com/nate-math/math-publish/tree/c11721f3e5615033cdbfda66a9740bd6b7a251d7).
Use `make release` at a clean commit. The standard packages and the
supplemental Lean packages have separate fingerprints.

| File under `build/` | Contents |
| --- | --- |
| `main.pdf` | Print manuscript |
| `arxiv.zip` | TeX sources, two vector figures and manuscript license |
| `hexagon.zip` | Standard package with Python scripts, Lean sources and licenses |
| `hexagon-lean.zip` | Complete source package with the Lean project, verifier and checked statements under `anc/` |
| `lean.zip` | Standalone Lean project, verifier and checked statements |
| `coverage.json`, `lean-audit.txt` | Claim inventory and Lean output |
| `proof-guide.html` | Local, searchable statement comparison, built with `make review` after `make release` |
| `release.json`, `bundles.json` | Commit and SHA-256 digests |

The standard Hexagon package includes the Lean project in `anc/lean/`.
[The bundler](verification/bundle.py) verifies the packaged sources
against the release commit. It adds the verifier and checked statements
to `hexagon-lean.zip` and also produces a standalone `lean.zip`.
The stock `math-publish hexagon plan` targets `hexagon.zip`.

Before a new deposit, the contributor should review the mathematics, sources,
[tool contributions](provenance/README.md), rights and
[deposit terms](https://hexagonmath.org/about), confirm the license,
text origin and human understanding fields, and complete the declarations
in `publication.toml`. Record any published version and proof commit in
[the version history](CHANGELOG.md).

## Licensing

[NOTICE.md](NOTICE.md) covers the manuscript, LaTeX sources, original
figures and PDF under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). Lean proofs,
scripts and build tooling use [Apache 2.0](LICENSE).
Third-party material keeps its original terms. See [CITATION.cff](CITATION.cff)
for citation details.

Both source archives include the notice and the manuscript license under
`anc/`. The Hexagon archive also includes the software license when it
contains code. Review the terms and the author declarations before submission.

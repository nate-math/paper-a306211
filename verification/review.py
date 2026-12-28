"""Pair typeset results with their Lean statements in a self-contained review file."""

import base64
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from verify import AXIOMS, check_output, names


BUILD = Path("build")
BASE = "https://github.com/nate-math/paper-a306211/blob/"
PREVIEW = r"""\usepackage[active,tightpage,pdftex]{preview}
\PreviewEnvironment{theorem}
\PreviewEnvironment{lemma}
\PreviewEnvironment{proposition}
\PreviewEnvironment{corollary}
\setlength\PreviewBorder{4pt}"""


def source_index():
    """Link the printed declarations to the named theorems at this revision."""
    loc = {}
    for path in sorted(Path("lean/Paper").glob("*.lean")):
        ns = []
        for number, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
            if m := re.match(r"^namespace ([\w.]+)$", line):
                ns.append(m[1])
            elif ns and line == "end " + ns[-1]:
                ns.pop()
            elif m := re.match(r"^(?:(?:private|protected) )?(?:theorem|lemma) ([\w.']+)", line):
                loc[".".join(ns + [m[1]])] = f"{path.as_posix()}#L{number}"
    return loc


def printed_types(report):
    output = report["lean_output"]
    check_output(names(report["claims"]), output)
    loc = source_index()
    result = {}
    start = 0
    for match in AXIOMS.finditer(output):
        name, deps = match.groups()
        text = output[start:match.start()].strip()
        if not text.startswith(name) or name not in loc:
            raise ValueError(f"Check the printed type and source location of {name}")
        result[name] = {"name": name, "source": loc[name], "text": text,
                        "axioms": deps or "No axioms"}
        start = match.end()
    if output[start:].strip():
        raise ValueError("Unexpected text at the end of the Lean report")
    return result


def typeset(folder, tex):
    (folder / "review.tex").write_text(tex, encoding="utf8")
    result = subprocess.run(
        ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
         "-output-directory=" + str(folder), str(folder / "review.tex")],
        cwd="paper", stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    if result.returncode:
        raise RuntimeError(result.stdout[-3000:].decode("utf8", errors="replace"))


def render(folder, rows, doc):
    # First obtain the actual equation labels, page numbers and counters.
    original = Path("paper/main.tex").read_text(encoding="utf8")
    for _ in range(3):
        typeset(folder, original)
    aux = (folder / "review.aux").read_text(encoding="utf8")
    pages = dict(re.findall(r"\\newlabel\{[^}]*\}\{\{(\d+\.\d+)\}\{(\d+)\}"
                            r"\{[^}]*\}\{theorem\.[^}]*\}", aux))
    # Reuse the complete auxiliary file on the preview pass for references.
    annotated = original.replace(r"\begin{document}", PREVIEW + "\n" + r"\begin{document}")
    typeset(folder, annotated)
    pdf = folder / "review.pdf"
    text = subprocess.check_output(["pdftotext", "-layout", pdf, "-"]).decode("utf8")
    snippets = [p for p in text.split("\f") if p.strip()]
    files = []
    for name in doc["paper"]["sources"]:
        if name.endswith(".tex"):
            for line, src in enumerate((Path("paper") / name).read_text(encoding="utf8").splitlines(), 1):
                if re.match(r"^\\begin\{(?:theorem|proposition|lemma|corollary)\}", src):
                    files.append(f"paper/{name}#L{line}")
    if len(rows) != len(snippets) or len(rows) != len(files) or len(rows) != len(pages):
        raise ValueError("Numbered environments differ from the audited inventory")
    for i, (row, snippet, source) in enumerate(zip(rows, snippets, files), 1):
        title = row["result"].split(". ", 1)[0]
        if title + "." not in snippet or "??" in snippet:
            raise ValueError(f"Check numbering and references in {title}")
        row["page"] = pages[title.split()[-1]]
        row["source"] = source
        svg = folder / f"{i}.svg"
        subprocess.run(["pdftocairo", "-svg", "-f", str(i), "-l", str(i), pdf, svg], check=True)
        row["image"] = "data:image/svg+xml;base64," + base64.b64encode(svg.read_bytes()).decode("ascii")


def main():
    manifest = json.loads((BUILD / "release.json").read_text())
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    if head != manifest["commit"] or subprocess.check_output(["git", "status", "--porcelain", "--",
                                                              "paper", "lean", "publication.toml"]):
        raise ValueError("Run make release with the current paper and proof sources")
    data = (BUILD / "coverage.json").read_bytes()
    if sha256(data).hexdigest() != manifest["coverage"]:
        raise ValueError("Coverage differs from the release manifest")
    doc = tomllib.loads(Path("publication.toml").read_text(encoding="utf8"))
    report = json.loads(data)
    proofs = printed_types(report)
    claims = report["claims"]
    # Show the main conclusion before the supporting lemmas.
    first = set("""infinitely_often_iff ending_block H_closed two_oscillation
        GF.generating_function stream_step Streaming.histogram_correct
        fives_profile length_spectrum fives_spectrum mean_distance switch_limit
        law_unique uniform_positions sharp_extremes fibInitial_limit fixed_windows
        window_transition window_threshold Gaps.hits_probability prefix_four_refined fourPosition_log""".split())
    for i, row in enumerate(claims, 1):
        row["proofs"] = [proofs[x] for x in row.pop("declarations", [])]
        row["proofs"].sort(key=lambda p: p["name"].removeprefix("RunAppend.") not in first)
        row["id"] = f"item-{i}"
    results = [r for r in claims if re.match(r"^(Theorem|Corollary|Lemma|Proposition) ", r["result"])]
    for row in results:
        row["id"] = row["result"].split()[1].rstrip(".")
    if not shutil.which("pdftocairo"):
        raise RuntimeError("Install Poppler utilities to build the guide")
    with tempfile.TemporaryDirectory(dir=BUILD) as tmp:
        render(Path(tmp).resolve(), results, doc)
    package = {"claims": claims, "commit": head, "base": BASE + head + "/",
               "results": len(results), "declarations": len(proofs)}
    template = Path("verification/review.html").read_text(encoding="utf8")
    content = template.replace("<!-- INVENTORY -->", json.dumps(package, ensure_ascii=False)
                               .replace("<", r"\u003c"))
    output = BUILD / "proof-guide.html"
    output.write_text(content, encoding="utf8")
    print(f"{output} contains {len(results)} results and {len(proofs)} printed declarations.")


if __name__ == "__main__":
    main()

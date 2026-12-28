"""Supplement a math-publish release with the verifier and checked statements.

The stock arxiv.zip, hexagon.zip and release.json stay intact. This
supplement is a separate upload candidate with its own fingerprint.
"""

from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
import subprocess
import tomllib
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

from verify import check_output, names


BUILD = Path("build")
MIB = 1 << 20


def digest(data):
    return sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def release_source(path, commit):
    data = subprocess.check_output(["git", "show", f"{commit}:{path}"])
    p = Path(path)
    require(p.resolve() == Path.cwd() / p and data == p.read_bytes(),
            f"Missing, linked or modified input: {path}")
    return data


def package(files):
    # Leave space for archive evidence and a generated file in the manifest.
    require(0 < len(files) <= 100, "Too many source files")
    require(len({k.casefold() for k in files}) == len(files), "Duplicate path")
    raw = BytesIO()
    with ZipFile(raw, "w") as archive:
        for path, data in sorted(files.items()):
            require(len(path) <= 500 and len(Path(path).name) <= 180 and
                    not Path(path).is_absolute() and "\\" not in path and
                    all(c and not c.startswith(".") for c in path.split("/")),
                    f"Invalid relative path: {path}")
            max_size = (100 if path.endswith(".pdf") else 4) * MIB
            require(0 < len(data) <= max_size, f"Invalid file size: {path}")
            if not path.endswith(".pdf"):
                data.decode("utf8")
            info = ZipInfo(path, (1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)
    data = raw.getvalue()
    require(len(data) <= 100 * MIB and len(data) + sum(map(len, files.values())) <= 250 * MIB,
            "Archive too large")
    return data


def main():
    release = json.loads((BUILD / "release.json").read_text(encoding="utf8"))
    head = release["commit"]
    require(git("rev-parse", "HEAD") == head and not git("status", "--porcelain"),
            "Run make release at a clean commit")
    doc = tomllib.loads(release_source("publication.toml", head).decode("utf8"))
    coverage = (BUILD / "coverage.json").read_bytes()
    require(digest(coverage) == release["coverage"], "Coverage changed")
    report = json.loads(coverage)
    require(report["claims"] == doc["claim"], "Stale inventory")
    check_output(names(doc["claim"]), report["lean_output"])
    stock = (BUILD / "hexagon.zip").read_bytes()
    require(digest(stock) == release["archives"]["hexagon"], "Source archive changed")
    with ZipFile(BytesIO(stock)) as archive:
        sources = {name: archive.read(name) for name in archive.namelist()}
    paper = doc["paper"]
    paths = {"lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"}
    excluded = {f"lean/{p}" for p in doc["lean"].get("exclude", [])}
    require(excluded == {"lean/Challenge.lean", "lean/Solution.lean"},
            "Exclude only the two Palomar comparison modules")
    paths.update(p for p in git("ls-tree", "-r", "--name-only", head, "lean").splitlines()
                 if p.endswith(".lean") and p not in excluded)
    require("lean/Paper.lean" in paths and "lean/Paper/Stack.lean" in paths,
            "Lean sources missing")
    proof = {p: release_source(p, head) for p in paths}
    expected = {p: release_source(f"paper/{p}", head)
                for p in paper["sources"] + paper["ancillary"]}
    expected.update({f"anc/{p}": data for p, data in proof.items()})
    expected["anc/LICENSE.txt"] = release_source("NOTICE.md", head)
    manuscript = doc["licenses"]["manuscript"]
    software = doc["licenses"]["software"]
    expected[f"anc/LICENSES/{manuscript}.txt"] = release_source(f"LICENSES/{manuscript}.txt", head)
    expected[f"anc/LICENSES/{software}.txt"] = release_source("LICENSE", head)
    require(sources == expected, "Packaged paper, licenses or Lean sources differ from the source commit")

    proof["verify.py"] = release_source("verification/verify.py", head)
    proof["coverage.json"] = coverage
    extras = {f"anc/{p}": proof[p] for p in ("verify.py", "coverage.json")}
    proof["LICENSE"] = sources[f"anc/LICENSES/{software}.txt"]
    require(sources.keys().isdisjoint(extras), "Duplicate ancillary file")
    manifest = {"commit": head, "main.pdf": digest((BUILD / "main.pdf").read_bytes()),
                "coverage.json": digest(coverage)}
    for dest, files in (("lean.zip", proof), ("hexagon-lean.zip", sources | extras)):
        data = package(files)
        (BUILD / dest).write_bytes(data)
        manifest[dest] = {"sha256": digest(data), "entries": len(files), "bytes": len(data)}
    (BUILD / "bundles.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n",
                                       encoding="utf8")
    print(json.dumps(manifest, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
# Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
"""Build the flat Hexagon LaTeX source package yaacov-pedersen-2010-hexagon.zip.

Hexagon compiles an uploaded zip with pdfLaTeX + BibTeX (no shell-escape), wants a
flat archive (no subdirectories, at most 99 files, no file over 4 MiB) and times out
on slow builds.  Starting from the generated arxiv.tex (run scripts/build_arxiv_tex.sh
or scripts/build_arxiv_pdf.sh first), this script

  * inlines every \\lstinputlisting{lean-listings/...} (honouring firstline/lastline)
    as a lstlisting environment with the same options, so the listing files do not
    count against the file limit and the Lean code is still printed with the same
    highlighting;
  * rewrites figures/<name> to the flat <name>;
  * writes hexagon/yaacov-pedersen-2010.tex next to the figures and references.bib,
    and zips that directory flat to yaacov-pedersen-2010-hexagon.zip.

If the inlined main file would exceed 4 MiB it is split into a few part files
(\\input from the main file).  The Lean listings of this writeup are small enough
that inlining them is the default; the listings are not omitted.

Usage: python3 scripts/build_hexagon.py
"""
from __future__ import annotations

import re
import shutil
import sys
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "arxiv.tex"
OUT_DIR = ROOT / "hexagon"
MAIN = "yaacov-pedersen-2010.tex"
ZIP = ROOT / "yaacov-pedersen-2010-hexagon.zip"
MAX_FILE = 4 * 1024 * 1024
MAX_FILES = 99

LST_RE = re.compile(
    r"\\lstinputlisting(?:\[([^\]]*)\])?\{lean-listings/([^}]+)\}"
)
FIG_RE = re.compile(
    r"(\\includegraphics(?:\[[^\]]*\])?\{)figures/([^}]+)\}"
)


def inline_listing(m: re.Match[str]) -> str:
    opts = [o.strip() for o in (m.group(1) or "").split(",") if o.strip()]
    first, last = 1, None
    keep: list[str] = []
    for o in opts:
        k, _, v = o.partition("=")
        if k.strip() == "firstline":
            first = int(v)
        elif k.strip() == "lastline":
            last = int(v)
        else:
            keep.append(o)
    path = ROOT / "lean-listings" / m.group(2)
    if not path.is_file():
        sys.exit(f"missing listing file: {path.relative_to(ROOT)}")
    lines = path.read_text(encoding="utf-8").split("\n")
    if lines and lines[-1] == "":
        lines = lines[:-1]
    chunk = lines[first - 1 : last]
    body = "\n".join(chunk)
    if "\\end{lstlisting}" in body:
        sys.exit(f"{m.group(2)} contains \\end{{lstlisting}}; cannot inline")
    opt = ("[" + ",".join(keep) + "]") if keep else ""
    return "\\begin{lstlisting}" + opt + "\n" + body + "\n\\end{lstlisting}"


def split_if_needed(tex: str) -> dict[str, str]:
    """Return {filename: content}. Split the body if the main file exceeds 4 MiB."""
    encoded = tex.encode("utf-8")
    if len(encoded) <= MAX_FILE:
        return {MAIN: tex}

    begin = "\\begin{document}"
    idx = tex.find(begin)
    if idx == -1:
        sys.exit("cannot split: \\begin{document} not found")
    preamble = tex[: idx + len(begin)]
    rest = tex[idx + len(begin) :]
    end = "\\end{document}"
    end_idx = rest.rfind(end)
    if end_idx == -1:
        sys.exit("cannot split: \\end{document} not found")
    body = rest[:end_idx]
    closer = rest[end_idx:]

    # Split on top-level \clearpage\section markers so each part stays well-formed.
    pieces = re.split(r"(?=\\clearpage\n)", body)
    parts: list[str] = []
    current = ""
    # Leave room in the main file for the preamble and \input lines.
    budget = MAX_FILE - 64 * 1024
    for piece in pieces:
        candidate = current + piece
        if current and len(candidate.encode("utf-8")) > budget:
            parts.append(current)
            current = piece
        else:
            current = candidate
    if current:
        parts.append(current)
    if len(parts) < 2:
        sys.exit(
            f"{MAIN} is {len(encoded)} bytes (over 4 MiB) and could not be split"
        )

    files: dict[str, str] = {}
    inputs: list[str] = []
    for i, part in enumerate(parts, start=1):
        name = f"yaacov-pedersen-2010-part{i}.tex"
        data = part if i > 1 else part
        if len(data.encode("utf-8")) > MAX_FILE:
            sys.exit(f"{name} is larger than 4 MiB after splitting")
        files[name] = data
        inputs.append(f"\\input{{{name}}}")
    files[MAIN] = preamble + "\n" + "\n".join(inputs) + "\n" + closer
    if len(files[MAIN].encode("utf-8")) > MAX_FILE:
        sys.exit(f"{MAIN} is larger than 4 MiB after splitting")
    print(f"split inlined source into {len(parts)} part files")
    return files


def main() -> int:
    if not TEX.is_file():
        sys.exit(
            "arxiv.tex not found; run scripts/build_arxiv_tex.sh "
            "or scripts/build_arxiv_pdf.sh first"
        )
    tex = TEX.read_text(encoding="utf-8")
    tex, n_lst = LST_RE.subn(inline_listing, tex)
    figs: list[str] = []

    def fig(m: re.Match[str]) -> str:
        name = m.group(2)
        if name not in figs:
            figs.append(name)
        return m.group(1) + name + "}"

    tex, n_fig = FIG_RE.subn(fig, tex)
    for bad in (
        "lean-listings/",
        "figures/",
        "\\lstinputlisting",
        "\\include{",
    ):
        if bad in tex:
            sys.exit(f"unresolved external reference left in tex: {bad}")
    leftover_inputs = [
        m.group(0)
        for m in re.finditer(r"\\input\{[^}]+\}", tex)
        if not m.group(0).startswith("\\input{yaacov-pedersen-2010-part")
    ]
    if leftover_inputs:
        sys.exit(f"unresolved \\input left in tex: {leftover_inputs[0]}")

    parts = split_if_needed(tex)

    if OUT_DIR.exists():
        shutil.rmtree(OUT_DIR)
    OUT_DIR.mkdir()
    for name, content in parts.items():
        (OUT_DIR / name).write_text(content, encoding="utf-8")
    for f in figs:
        src = ROOT / "figures" / f
        if not src.is_file():
            sys.exit(f"missing figure: figures/{f}")
        shutil.copy2(src, OUT_DIR / f)
    shutil.copy2(ROOT / "references.bib", OUT_DIR / "references.bib")

    files = sorted(p for p in OUT_DIR.iterdir() if p.is_file())
    if any(p.is_dir() for p in OUT_DIR.iterdir()):
        sys.exit("hexagon staging directory is not flat")
    if len(files) > MAX_FILES:
        sys.exit(f"{len(files)} files exceeds Hexagon's limit of {MAX_FILES}")
    for p in files:
        if p.stat().st_size > MAX_FILE:
            sys.exit(f"{p.name} is larger than 4 MiB")
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as z:
        for p in files:
            z.write(p, p.name)
    largest = max(files, key=lambda p: p.stat().st_size)
    print(
        f"inlined {n_lst} listings, flattened {n_fig} figure references "
        f"({len(figs)} figures)"
    )
    print(
        f"wrote {ZIP.relative_to(ROOT)} ({ZIP.stat().st_size} bytes, "
        f"{len(files)} files, largest {largest.name} {largest.stat().st_size} bytes)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

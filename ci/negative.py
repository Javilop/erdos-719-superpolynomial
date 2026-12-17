"""Verify that edits fail where intended. No original source is modified."""
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory

formal = Path(__file__).resolve().parents[1] / "formal"
cases = [
    ("repair budget", "Arithmetic", "14 * m ≤ Z", "13 * m ≤ Z"),
    ("conditional budget", "Arithmetic", "16 * h ≤ p", "15 * h ≤ p"),
    ("isolation threshold", "Selection", "7 * (∑", "8 * (∑"),
]
with TemporaryDirectory(dir=formal) as folder:
    file = Path(folder) / "Negative.lean"

    def reject(label, src, expected):
        file.write_text(src)
        p = sp.run(["lake", "env", "lean", str(file.relative_to(formal))],
                   cwd=formal, text=True, capture_output=True)
        detail = p.stdout + p.stderr
        if p.returncode == 0 or "error" not in detail or expected not in detail:
            raise RuntimeError(f"Unexpected result for {label}:\n{detail}")
        print(f"Rejected edit to {label} as expected.", flush=True)

    for label, module, old, new in cases:
        original = (formal / (module + ".lean")).read_text()
        assert original.count(old) == (2 if module == "Selection" else 1)
        reject(label, original.replace(old, new), "linarith failed")

    # Exact equality at both bounds for t=2. Vary only the intended condition.
    proof = (formal / "Audit.lean").read_text().split("example (H :")
    assert len(proof) == 2
    src = "import Superpolynomial\nexample (H :" + proof[1]
    n = 2**87
    assert str(n) in src
    reject("order raised by one", src.replace(str(n), str(n+1)), "decide")
    # Use n=1, so that only the rank hypothesis is false.
    low = src.replace(str(n), "1").replace("8589934591", "8589934590")
    reject("rank lowered by one", low.replace("8589934592", "8589934591"), "decide")

"""Verify that weakening critical hypotheses breaks the supplied proofs."""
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
    for label, module, old, new in cases:
        original = (formal / (module + ".lean")).read_text()
        assert original.count(old) == (2 if module == 'Selection' else 1)
        file.write_text(original.replace(old, new))
        p = sp.run(["lake", "env", "lean", str(file.relative_to(formal))],
                   cwd=formal, text=True, capture_output=True)
        detail = p.stdout + p.stderr
        if p.returncode == 0 or "error" not in detail or "linarith failed" not in detail:
            raise RuntimeError(f"Unexpected result for {label}:\n{detail}")
        print(f"Rejected edit to {label} as expected.", flush=True)

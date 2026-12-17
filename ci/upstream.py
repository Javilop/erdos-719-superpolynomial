"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "SuperSauer.normalize",
    "SuperSauer.conditional_sum",
    "SuperSauer.rounding",
    "SuperSauer.isolation",
    "SuperSauer.extract_set",
    "SuperSauer.two_common",
    "SuperSauer.one_external",
    "SuperSauer.Light.heavy",
    "SuperSauer.Regime.levels_bound",
    "SuperSauer.reduce_all",
    "SuperSauer.repair_one",
    "SuperSauer.deletion_choice",
    "SuperSauer.face_cover",
    "Sauer.residue_bound",
    "Sauer.erdos_719_of_cover",
    "SuperSauer.erdos_719_explicit",
    "SuperSauer.log_choice",
    "SuperSauer.erdos_719_log",
    "SuperSauer.erdos_719_coefficients",
    "SuperSauer.erdos_719_powers"
}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    explicit = statement((formal / "Superpolynomial.lean").read_text(), "erdos_719_explicit")
    require(explicit == "∀ t : ℕ, 2 ≤ t → ∀ r : ℕ, (1024*t)^(t+1) ≤ r+1 → "
            "∀ n : ℕ, 16^(t+1)*n ≤ (r+1)^(t+1) → ∀ H : Finset (Finset (Fin n))," + body,
            "Unexpected degree theorem")
    source = (formal / "Asymptotic.lean").read_text()
    scope = "∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → "
    family = "∀ H : Finset (Finset (Fin n))," + body
    require(statement(source, "erdos_719_log") == scope
            + "∀ n : ℕ, (n:ℝ) ≤ exp ((log r)^2 / log (log r)) → " + family,
            "Unexpected logarithmic range")
    require(statement(source, "erdos_719_coefficients") == scope
            + "∀ c : ℝ, c ≤ 1 → ∀ n : ℕ, (n:ℝ) ≤ exp (c * (log r)^2 / log (log r)) → " + family,
            "Unexpected coefficient range")
    require(statement(source, r"erdos_719_powers \(d : ℕ\)") == scope
            + "∀ n : ℕ, n ≤ r^d → " + family, "Unexpected powers")
    print(f"Five definitions and four restricted conclusions match Formal Conjectures at {rev}.")


def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")

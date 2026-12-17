import Superpolynomial
import Asymptotic
#print axioms SuperSauer.normalize
#print axioms SuperSauer.conditional_sum
#print axioms SuperSauer.rounding
#print axioms SuperSauer.isolation
#print axioms SuperSauer.extract_set
#print axioms SuperSauer.two_common
#print axioms SuperSauer.one_external
#print axioms SuperSauer.Light.heavy
#print axioms SuperSauer.Regime.levels_bound
#print axioms SuperSauer.reduce_all
#print axioms SuperSauer.repair_one
#print axioms SuperSauer.deletion_choice
#print axioms SuperSauer.face_cover
#print axioms Sauer.residue_bound
#print axioms Sauer.erdos_719_of_cover
#print axioms SuperSauer.erdos_719_explicit
#print axioms SuperSauer.log_choice
#print axioms SuperSauer.erdos_719_log
#print axioms SuperSauer.erdos_719_coefficients
#print axioms SuperSauer.erdos_719_powers

#check SuperSauer.face_cover
#check SuperSauer.erdos_719_explicit
#check SuperSauer.erdos_719_log
#check SuperSauer.erdos_719_coefficients

/- The two inequalities of Corollary 2 attain equality here. -/
example (H : Finset (Finset (Fin 154742504910672534362390528))) (h : H.IsUniform 8589934591) :
    ∃ D : Finset (Finset (Fin 154742504910672534362390528)),
      H.IsCompleteHypergraphDecomposition 8589934591 D ∧
        D.card ≤ Hypergraph.cliqueExtremalNumber 154742504910672534362390528 8589934591 8589934592 :=
  SuperSauer.erdos_719_explicit 2 (by decide) 8589934591 (by decide)
    154742504910672534362390528 (by decide) H h

# Mathematical sources and software

The bibliography in [the article](paper.pdf) credits the arguments used here. In particular, Nicolas Fernando Martini's [cubic and quartic construction](https://github.com/rolottr/erdos-719/blob/e6dda6c2b6960567b26aa18ad6a0250e4d92fa12/Erdos719/SharperCubic.lean) was the starting point. The article compares the resulting estimate with [his general polynomial range](https://github.com/rolottr/erdos-719/blob/e619948e52320f5c86888e3cd0e44efe31829317/Erdos719/SuperPoly.lean). The private-member exchange follows work by Yu and by Davis and collaborators.

The verification infrastructure adapts scripts from [Javi Lopez's earlier repository](https://github.com/Javilop/erdos-719-quadratic/tree/9ea6a0a20f9aa144541efd4dc29c7da447cbce11) under MIT. Lean, Mathlib and their dependencies retain their respective licenses.

[Statement.lean](formal/Statement.lean) contains five definitions extracted from [Formal Conjectures, Finite.lean](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean). Copyright 2026 The Formal Conjectures Authors. [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The import list is adapted and unrelated definitions are omitted. The definition texts are unchanged.

The conclusions in [Superpolynomial.lean](formal/Superpolynomial.lean) and [Asymptotic.lean](formal/Asymptotic.lean) adapt [the statement of Problem 719](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjectures/ErdosProblems/719.lean) by restricting its parameters. The original statements retain the attribution and license above.

The modules Base, Packing, Contacts, Residues, Decomposition and Statement reuse material from the earlier repository linked above. Code authored for the earlier repository, aside from the credited Formal Conjectures material, is used under MIT, copyright 2026 Javi Lopez.

# Kernel axiom audit

Lean reported dependencies for 8 distinct declarations in 8 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Neck.fixed_masses` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.lemma_3_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.physical_entropy` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.returning_arc` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.stable_trace` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.unstable_graph` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Neck.whole_circle` | 4 | `Classical.choice`, `Quot.sound`, `propext` |

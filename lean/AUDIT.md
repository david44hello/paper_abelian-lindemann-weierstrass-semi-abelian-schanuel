# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SemiAbelianSchanuel.Paper.ambient_group_ad_and_transfer` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_2_general_tuple_schanuel` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_4_elliptic_lw_bw25_conj23` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_6_part1_elliptic_logs_with_periods` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_6_part2_ordinary_elliptic_4exp` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_6_part3_strong_elliptic_4exp` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.corollary_1_7_strong_abelian_4exp` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.elliptic_period_pi_and_linear_cob_pure` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.four_field_additivity_pure` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.lemma_2_3_part1_no_toric_vector` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.lemma_2_3_part2_no_abelian_subvariety` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.lemma_3_1_zero_residue_and_case1` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.lemma_3_2_compact_albanese_and_case2` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.lemma_4_1_wustholz_nontorsion` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.maurer_cartan_cancellation_and_elliptic_det` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.nonvacuous_ambient_group_and_elliptic` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.nonvacuous_split_motive_setup` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.proposition_2_2_part1_unipotent_radical` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.proposition_2_2_part2_algebraic_endpoint_base` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.remark_2_1_section_change_preserves_field` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.theorem_1_1_split_semi_abelian_schanuel` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.theorem_1_3_abelian_lindemann_weierstrass` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.theorem_1_5_semi_abelian_logarithms` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SemiAbelianSchanuel.Paper.ufd_two_by_two_four_exponentials_pure` | 22 | `Classical.choice`, `Quot.sound`, `propext` |

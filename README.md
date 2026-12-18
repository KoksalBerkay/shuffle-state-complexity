# A linear deficit in the state complexity of shuffle

[Köksal Berkay Denktaş](https://orcid.org/0009-0008-9261-1007) · [Manuscript PDF](paper/Denktas%20-%20A%20linear%20deficit%20in%20the%20state%20complexity%20of%20shuffle.pdf)

For two complete deterministic finite automata on a common alphabet, the paper proves that the logarithm of the worst-case shuffle state complexity for equal input sizes is N² − Θ(N). In particular, the 2016 upper bound of [Brzozowski et al.](https://doi.org/10.1007/978-3-319-41114-9_6) is not attained for sufficiently large equal inputs. A three-letter construction with strongly connected minimal operands achieves the lower-bound order. The exact maximum remains open.

[Zenodo preprint · DOI 10.5281/zenodo.25377196](https://doi.org/10.5281/zenodo.25377196)

## Reproduce the checks

Run ./check.sh with Lean 4.36.0 and Python 3. The Lean file imports Init and needs no Mathlib. Set LEAN=/path/to/lean to use an existing Lean 4.36.0 binary. To compile the manuscript, run pdflatex paper.tex twice in the paper directory.

| Claim | Verification |
| --- | --- |
| One-letter predecessor criterion (Lemma 2) | ShuffleCore.one_step_iff_largest_source, one_step_iff_every_cell_covered, no_predecessor_iff_uncovered_cell |
| Local obstruction and partner incidence identities | omitted_row_obstruction, omitted_column_obstruction, row_partner_used_at_most_once, column_partner_used_at_most_once |
| Local rotations and ternary deletion and acceptance | pure_row_step, pure_column_step, y_deletes_one, y_acceptance_test |
| 4×4 reachable and distinguishable targets | ShuffleCore.FourByFour.four_by_four_certificate, four_by_four_targets_distinct, four_by_four_separated |
| General asymptotic upper and lower bounds, including the probabilistic counting | Proofs in the manuscript |

[AXIOMS.txt](AXIOMS.txt) records the axiom audit. The Python replay covers 1,600 deletion targets, 784 distinguishing words, 200 strongly connected minimal operands, and 1,408 finite last-letter checks.

## License and citation

[CC BY 4.0](LICENSE). See [CITATION.cff](CITATION.cff) for citation metadata.

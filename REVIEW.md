# Review draft for the subgroup clause of MO 279991

[Proposed statement](statements/mo-279991.lean#L67) · [Matching proof](proofs/mo-279991.lean#L259) · [Paper](Factorization.md#3-a-direct-counterexample-on-the-equator) · [Original question](https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection)

This branch is for maintainer feedback on splitting out the subgroup clause. The original question also asks for a general characterization and leaves the treatment of nontransverse intersections unspecified. Neither file has been merged into Left to Solve.

**Scope.** The threshold is two, using the [published self-Floer rank of the equator over 𝔽₂](https://arxiv.org/pdf/1510.08031#page=38). The theorem proves a geometric obstruction to a subgroup with that threshold. The three maps witnessing failure of closure are transverse. The statement does not define a general singular intersection multiplicity or construct Floer homology.

**Local validation.** The project statement checker compiled `OMA.S_mo_279991.main`. Its single `sorry` is the project's required statement placeholder. In an isolated copy of the project with this proposed statement staged as the target, the proof checker verified `OMA.solution` against that exact type. It reported a successful statement guard and only `propext`, `Classical.choice` and `Quot.sound`. Both checks ran inside offline Windows Sandbox. These local results do not establish acceptance of the split or of a translation by the maintainers.

| Checked input | SHA-256 |
|---|---|
| statements/mo-279991.lean | `fbe2adf8e10cdc9e06baad8f956dc160d1ab39e7abd64f8a00025b3ed8617924` |
| proofs/mo-279991.lean | `da6cb7c7c41c30e885b389b28039c9de60445b24f08f54ae7a5f4057d9f78949` |

The proof file uses the project's generated `OMAStatements` module and `type_of%` guard. For a standalone build, use the [main branch](https://github.com/asynchronousstate/lagrangian-intersections) and its Lake instructions. That package proves the same subgroup obstruction without importing any placeholder.

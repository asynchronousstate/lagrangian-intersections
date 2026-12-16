# Excessive Lagrangian intersections

[Read the paper](Factorization.md) · [Lean subgroup theorem](SphereGroup.lean#L71) · [MathOverflow 279991](https://mathoverflow.net/questions/279991/excessive-lagrangian-intersection)

**Two Hamiltonian diffeomorphisms of the sphere each produce four transverse crossings of the equator. Their composition produces two.** The equator has self-Floer rank two over 𝔽₂, so this gives a negative answer to the general subgroup question. All three pairs are transverse. The conclusion is independent of how one counts singular intersections.

For a point $(x,y,z)$ on the unit sphere, the Hamiltonian $H_{a,b}=a x^2/2+b x$ fixes $x$ and rotates the $(y,z)$ plane by $ax+b$ at time one. On the equator the output height is $y\sin(ax+b)$. The two maps use $(a,b)=(1,0)$ and $(-1,1/4)$. Their angles add.

| Map | Rotation angle | Transverse crossings |
|---|---|---:|
| $f$ | $x$ | 4 |
| $g$ | $1/4-x$ | 4 |
| $g\circ f$ | $1/4$ | 2 |

## What Lean proves

- [Shears.lean](Shears.lean) constructs smooth global flows, proves the Hamiltonian equation on the sphere, and checks the exact counts and transversality. See `EquatorShears.Sphere.sphere_442`.
- [SphereGroup.lean](SphereGroup.lean) imports Shears and passes to permutations of the sphere. The theorem `EquatorShears.Sphere.no_subgroup` rules out any subgroup that agrees with the more-than-two rule on all the transverse autonomous maps defined here. Any subgroup of Hamiltonian diffeomorphisms satisfying that rule would give such a permutation subgroup.
- [Excess.lean](Excess.lean) proves a group-action factorization under explicit point motion and regularization hypotheses. It also proves the rank identity for a finite-dimensional square-zero differential and the resulting count criterion.

The paper proves simultaneous approximation for finite families of compact Lagrangian pairs and derives a fixed-product factorization theorem. Its geometric perturbation arguments are written mathematics. In the threshold argument $b_0$ is a nonnegative integer. The self-Floer rank of the equator is a [published input from Smith, p. 38](https://arxiv.org/pdf/1510.08031#page=38). The full source question also asks for a general characterization and leaves nontransverse multiplicities unspecified.

## Reproducing the proof

Use Lean 4.33.1 with Lake and the included manifest. Mathlib is pinned to [0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). From this directory, run

```sh
lake exe cache get
lake build
```

The modules print axiom reports for the principal theorems. The reported dependencies are `propext`, `Classical.choice` and `Quot.sound`. The proof modules have no placeholders. Checks were performed inside offline Windows Sandbox with the pinned dependencies already staged.

## Record

Prepared by [@asynchronousstate](https://github.com/asynchronousstate) with OpenAI Codex, 15 December 2026. [Left to Solve team note 2709107](https://lefttosolve.com/api/desk/board?problem=mo-279991&since=2709106) records the construction and the hashes of the paper, Shears.lean and Excess.lean. The note's translation warning refers to the unresolved scope of the complete catalog question. SphereGroup.lean was added after the note. [SHA-256 checksums](SHA256SUMS) cover all four files in this release.

This is an independent research draft. Publication here does not imply a Left to Solve acceptance or a determination of priority.

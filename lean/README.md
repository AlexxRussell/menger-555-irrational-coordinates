# The dimension of the set of sequences in ℓ² with exactly k irrational coordinates

Alexander J. D. Russell  
[ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460)

This supplement proves that for every positive integer k the real Hilbert subspace of sequences with exactly k irrational coordinates, in the norm topology, has Lebesgue covering dimension k + 1. The k positions depend on the sequence.

Karl Menger posed the question on 2 June 1961 in the [New Scottish Book, vol. II, no. 555, scan page 170](https://wmi.uwr.edu.pl/wp-content/uploads/sites/288/2022/11/ksiega_szkocka_2.pdf#page=170). The [printed edition](https://doi.org/10.1007/978-3-319-22897-6_9) gives the problem on page 312.

## What is checked

Start with `Verify.lean`. The theorem `frozen_cover_statement` uses only the ambient Mathlib space, real irrationality and an explicit finite refinement condition in its type. It counts the indices of the irrational entries by a finite set with membership in both directions. For each positive k it proves both of the following.

* Every finite open cover admits a finite open refinement in which every point occurs at most k + 2 times.
* Some finite open cover admits no such refinement with multiplicity at most k + 1.

The two bounds specify the dimension exactly by monotonicity. The file binds this statement to `Menger.dimension_exact` and prints the axioms of five results. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Use the stock `leanprover/lean4:v4.33.1` toolchain. The Lake manifest pins Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474` and fixes the revisions of all eight additional packages. From this directory, with Elan and Git available, fetch the dependencies and compiled Mathlib cache.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true -t0 Verify.lean
```

For an independent build run `python3 check.py` after obtaining those dependencies. The script uses the stock Lean executable directly. It builds every module in a fresh temporary directory, treats warnings as errors, validates the five axiom reports, runs `leanchecker` on each module and runs `leanchecker --fresh` on both the result and its independent statement. It checks the input file hashes again after replay. Kernel replay can take considerably longer than elaboration.

If a matching set of packages is already built, the following runs offline. Supply the directory containing the Mathlib checkout and the other eight checkouts.

```sh
python3 check.py --packages /path/to/existing/.lake/packages
```

The optional `--quick` flag runs the fresh compilation and axiom checks and skips the separate kernel replay. The script needs Python 3.9 or newer and no third-party Python packages.

## Files and dependencies

| Result | Files |
| :-- | :-- |
| Space, exact rationality pattern and partitions | Statement |
| Geometry of finite prefixes and nested sections | Hilbert, Prefix, Fusion |
| Baire category and the closed relation on a cube | Insert, Matching |
| Upper bound by dense disjoint sets of cuts | Boxes, Separate, Upper |
| Cubical parity and Poincaré–Miranda | Cochain, Grid, Miranda |
| Ambient signs and translated cube argument | Signs, Plane, Lower |
| Both inequalities for the partition criterion | Menger.lean |
| Equivalence with finite open covers | Cover, Refine, Layers, Partitions |
| Main result in terms of open covers | MengerDimension.lean |
| Direct theorem statement and axiom reports | Verify.lean |

The named component files are in `Menger/`. The proof uses no numerical computation or external mathematical certificate.

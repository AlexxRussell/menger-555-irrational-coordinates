# Menger's Problem 555 on irrational coordinates

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460)

Let $X_k$ consist of the real square-summable sequences with exactly $k$ irrational entries. The positions of those entries can change from one sequence to the next. In the norm topology,

$$\dim X_k=k+1 \qquad (k\ge 1).$$

This is the covering-dimension statement of [the paper](https://doi.org/10.5281/zenodo.25671465) answering [Problem 555 of the New Scottish Book](https://wmi.uwr.edu.pl/wp-content/uploads/sites/288/2022/11/ksiega_szkocka_2.pdf#page=170). In [`Menger.covering_dimension`](Challenge.lean) each finite open cover has a finite open refinement of multiplicity at most $k+2$, while multiplicity at most $k+1$ cannot always be achieved. The theorem refers directly to Mathlib's `lp` space and the induced topology.

## Proof

For the [upper bound](IrrationalCoordinates/Menger/Upper.lean), scalar coordinates together with the norm determine the topology. At most $k$ scalar coordinates and the norm can meet the chosen irrational cuts. This leaves a free choice among $k+2$ disjoint sets of cuts.

For the [lower bound](IrrationalCoordinates/Menger/Lower.lean), the first $k$ coordinates and the norm specify $k+1$ pairs of closed sets. The [Poincaré–Miranda argument](IrrationalCoordinates/Menger/Miranda.lean) forces a common zero on a boundary. The [selection argument](IrrationalCoordinates/Menger/Matching.lean) matches rational coordinates on the cube with irrational coordinates inserted into the tail, giving exactly $k$ irrational entries.

The [dimension equivalence](IrrationalCoordinates/MengerDimension.lean) passes between partitions and finite open covers. The two implications are proved in [Partitions](IrrationalCoordinates/Menger/Partitions.lean) and [Refine](IrrationalCoordinates/Menger/Refine.lean).

## Verification

This branch uses Lean 4.37.1. The committed manifest pins Mathlib v4.37.1. With Elan and Git installed, start from a fresh checkout on Linux with bubblewrap available and run as an ordinary user.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

[Challenge.lean](Challenge.lean) states the theorem independently. The single deliberate placeholder is confined to that file. [Solution.lean](Solution.lean) imports the [proof library](IrrationalCoordinates.lean) and prints the axiom dependencies of each result. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [preflight workflow](.github/workflows/palomar.yml) runs the full Palomar mechanical check on pushes to this branch.

The [v1.0.0 release](https://github.com/AlexxRussell/menger-555-irrational-coordinates/tree/v1.0.0) preserves the paper and original Lean 4.33.1 sources. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The code in this branch uses the [MIT licence](LICENSE). The archived paper retains its original licence.

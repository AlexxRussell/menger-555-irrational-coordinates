# Karl Menger's Problem 555: Irrational Coordinates in Hilbert Space

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25671465](https://doi.org/10.5281/zenodo.25671465)

[Read the paper (PDF)](paper/menger.pdf) · [LaTeX source](paper/menger.tex) · [Inspect the formal statement](lean/Verify.lean) · [Lean reproduction guide](lean/README.md) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

For every positive integer $k$, the subspace of real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ consisting of sequences with **exactly $k$ irrational coordinates** (with the positions of the irrational entries allowed to vary from point to point) has Lebesgue covering dimension **$k + 1$** in the norm topology.

This answers Karl Menger's Problem 555 in the *New Scottish Book* (dated 2 June 1961, vol. II, scan p. 170; reprinted in R. D. Mauldin, ed., *The Scottish Book*, 2nd ed., Springer, 2015, ch. 9, p. 312).

## Proof Idea

- **Upper bound ($\le k + 1$):** The coordinate projections together with the $\ell^2$-norm determine the topology. Choosing a family of disjoint dense sets of irrational numbers bounds the covering dimension because at most $k$ scalar coordinates and the norm can meet those sets simultaneously.
- **Lower bound ($\ge k + 1$):** Any hypothetical small-order partition reduces to a system of $k + 1$ continuous equations on a cube. The Poincare-Miranda theorem forces the projection of the common zero set to meet the relevant boundary, and a closed-relation selection lemma inserts one irrational coordinate in the remaining sequence for each fixed rational coordinate in the cube, yielding a common zero with exactly $k$ irrational entries.

## Formal Verification (Stock Lean 4.33.1)

The main theorem is formally verified from scratch in unmodified stock Lean `4.33.1` across 21 modules in `lean/` (using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`), together with the standalone specification file [lean/Verify.lean](lean/Verify.lean) and reproduction script [lean/check.py](lean/check.py).

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel checks the main theorem using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and verification scripts.

# Lean formalization

Lean 4 + Mathlib formalization of V. Prakash, "A Short Proof of Twin-Quotient
Decomposition and Orbit Lifting", Preprints.org (2026),
[doi:10.20944/preprints202609.1249.v1](https://doi.org/10.20944/preprints202609.1249.v1).

Every result in the note is fully proved: no `sorry`, and only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). CI rebuilds the proofs and checks the
axioms on every push (`scripts/CheckAxioms.lean`).

## Build

```sh
cd lean
lake exe cache get   # download prebuilt Mathlib
lake build
lake env lean scripts/CheckAxioms.lean
```

Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`.

## Paper to Lean

| Paper | Lean name | File |
|---|---|---|
| Eq. (1), twin relation | `Twin`, `twin_iff` | `Twin.lean` |
| Lemma 1, `(u v)` ∈ Aut iff twins | `twin_iff_swap_mem_Aut` | `Twin.lean` |
| Lemma 1, equivalence relation | `twin_equivalence` | `Twin.lean` |
| Lemma 1, `K = ∏ Sym(C)` ≤ Aut(G) | `K`, `K_mulEquiv_pi`, `K_le_Aut` | `Twin.lean` |
| Lemma 1, `G[C]` complete or empty | `class_complete_or_empty` | `Twin.lean` |
| Lemma 1, `G[C,D]` complete bipartite or empty | `bipartite_complete_or_empty` | `Twin.lean` |
| Twin quotient `Q`, colour (2), `A`, `𝒞₊` | `Q`, `tau`, `colour`, `A`, `Cplus` | `Quotient.lean` |
| Lemma 3, `ρ`, short exact sequence (3) | `rho`, `rho_ker`, `rho_surjective`, `short_exact` | `Quotient.lean` |
| Lemma 3, `f = ⋃ f_C` is in Aut(G), `ρ(f) = σ` | `assemble`, `assemble_mem_Aut`, `rho_assemble` | `Quotient.lean` |
| Corollary 4, section `s`, `Aut(G) ≅ K ⋊ A` | `sec`, `rho_sec`, `phi`, `cor4`, `cor4_apply` | `Split.lean` |
| Corollary 4, `(σ·k)_D = k_{σ⁻¹(D)}` | `phi_block` | `Split.lean` |
| Eqs. (4)–(6), `U`, `X`, `I` | `U`, `X`, `I` | `Orbits.lean` |
| `Γ_H = ρ⁻¹(H)` | `Gamma`, `mem_Gamma` | `Orbits.lean` |
| Theorem 5, eq. (7) | `eq7` | `Orbits.lean` |
| Theorem 5, eq. (8) | `eq8` | `Orbits.lean` |
| Theorem 5, blocks nonempty | `eq7_nonempty`, `eq8_nonempty` | `Orbits.lean` |
| Theorem 5, the two families are disjoint | `eq8_disjoint` | `Orbits.lean` |
| Theorem 5, `H = A` gives Aut(G) | `Gamma_A`, `eq7_full`, `eq8_full` | `Orbits.lean` |
| Corollary 6 | `cor6_vertices`, `cor6_edges` | `Orbits.lean` |
| Corollary 7, (9) | `cor7_vertex`, `cor7_edge` | `Orbits.lean` |
| Corollary 7, refinement | `cor7_refines` | `Orbits.lean` |
| Corollary 7, (10) | `cor7_count_vertices`, `cor7_count_edges` | `Orbits.lean` |

## Modelling choices

- `Aut(G)`, `K`, `A` and `Γ_H` are subgroups of permutation groups, not abstract groups.
  `K_mulEquiv_pi` gives the isomorphism of `K` with `∏_C Sym(C)`.
- `L x = {ℓ(x) : ℓ ∈ L}` is defined directly (`orb`) for vertices (`vact`) and
  unordered pairs (`eact`, `ℓ{u,v} = {ℓ(u), ℓ(v)}`).
- `X(F)` is the set of pairs whose pair of classes lies in `F`. This is the union in (5).
- The class ordering in Corollary 4 is indexed from 0 (`Fin |C|`).
- Remarks 2, 8 and 9 (examples and interpretation) are not formalized.

## AI use

The Lean code was written by Claude Opus 5.5 (Anthropic), in Claude Code, at the
author's direction, from the preprint. Lean's kernel checks every proof. The author is
responsible for the final content.

## Scope

Lean checks the mathematics of the preprint, the theorem GraphCrunch relies on. It does
not check that GraphCrunch's C and Python code implement that theorem correctly. That
is tested separately by `make test` (brute-force comparison on 1258 graphs).

MIT licence, see `../LICENSE`.

# Symmetric hypergraph theorem

Let `H = (S, E)` be a hypergraph with finite vertex set `S` of size `m` and edges `E`, a set of subsets of `S`. Suppose its automorphism group (permutations of `S` mapping edges onto edges) acts transitively on `S`, and that the independence number `α(H)` (largest size of an edge-free subset) is positive. Then the chromatic number `χ(H)` (least number of colours with no monochromatic edge) is a finite number and `χ(H) ≤ 1 + ln m / (−ln(1 − α(H)/m))`. The statement excludes the degenerate case `α(H) = 0`; when `α(H) = m` (no edges) the Lean logarithm is `0` and the bound reads `χ ≤ 1`.

**Source:** Wikipedia, "Symmetric hypergraph theorem"; R. Graham, B. Rothschild, J. Spencer, *Ramsey Theory*, 2nd ed., Wiley (1990).
**Status:** verified, Tier 3.

## What is checked

`Theorems/SymmetricHypergraph/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

A deterministic greedy cover, with no probability. Let `I` be a largest independent set, `α = |I|`, `q = 1 − α/m`.
1. Averaging over the transitive automorphism group (double counting): for any vertex set `U` some automorphism `g` has `m·|{x ∈ I : g x ∈ U}| ≥ |I|·|U|`, so `g(I)` covers at least an `α/m` fraction of `U`.
2. Iterating, there are `k` automorphisms whose images of `I` leave at most `m·q^k` vertices uncovered.
3. For `k = ⌊ln m / (−ln q)⌋ + 1` this is less than `1`, so the images cover everything.
4. Images of `I` are independent, so colouring each vertex by an index of a covering image gives a proper colouring with `k` colours. The case `α = m` is handled separately.

Main Mathlib lemmas: `MulAction.exists_smul_eq`, `Finset.card_nbij'`, `Finset.sum_comm`, `Finset.sum_lt_sum_of_nonempty`, `Nat.sSup_mem`, `Real.log_mul`, `Real.log_pow`, `Nat.lt_floor_add_one`, `Nat.floor_le`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.

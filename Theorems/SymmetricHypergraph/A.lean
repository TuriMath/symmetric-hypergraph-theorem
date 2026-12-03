import Mathlib

/-!
# Symmetric hypergraph theorem — statement A (Noether)

Source (issue TuriMath/symmetric-hypergraph-theorem#1, Wikipedia "Symmetric hypergraph theorem",
citing Graham–Rothschild–Spencer, *Ramsey Theory*, 2nd ed.):

> Let H = (S, E) be a symmetric hypergraph. Let m = |S|, χ(H) its chromatic number,
> α(H) its independence number. Then χ(H) ≤ 1 + ln m / (−ln(1 − α(H)/m)).

## Modelling choices
* Vertex set `S` is a finite type `V : Type` (`Fintype V`); `m = Fintype.card V`.
  Every finite set is in bijection with some `Fin n : Type`, so `Type` (universe 0) loses nothing.
* Edges: `E : Set (Finset V)`, an arbitrary family of finite subsets of `S`; no common size,
  no non-emptiness assumed.
* Automorphism: a permutation `σ` of `V` with `e ∈ E ↔ σ '' e ∈ E` for every `e`
  (so `σ` maps `E` onto `E`). They form the subgroup `autGroup E ≤ Equiv.Perm V`.
* Symmetric: `MulAction.IsPretransitive (autGroup E) V`, Mathlib's "transitive action".
* Proper colouring with `k` colours: `c : V → Fin k` such that every edge contains two vertices
  of different colours (no monochromatic edge). Empty and one-vertex edges are monochromatic.
* `χ(H) : ℕ∞` is the least `k` admitting a proper colouring (`⊤` if none), as in
  `SimpleGraph.chromaticNumber`.
* Independent set: `I : Finset V` containing no edge. `α(H)` is the largest size of one
  (`sSup`, bounded by `m`).
* `ln` is `Real.log`; the inequality is in `ℝ`.

## Degenerate cases (decided here)
* `α(H) = 0`: then (by symmetry, for `m ≥ 1`) some edge has at most one vertex, no proper colouring
  exists (`χ = ⊤`) and the right-hand side divides by `−ln 1 = 0`. The formula is meaningless,
  so we **assume `0 < α(H)`**. This also excludes `m = 0` (where `α = 0`). For `m ≥ 1` and symmetric
  `H`, `0 < α(H)` is equivalent to "every edge has at least two vertices", i.e. to `χ(H)` being finite.
* `α(H) = m` (no edges): kept. Then `χ = 1` and `ln(1 − α/m) = Real.log 0 = 0`, so Lean's
  right-hand side is `1 + ln m / 0 = 1`, which equals the extended-real value
  `1 + ln m / (+∞) = 1`. The statement there is true and not junk-dependent in a misleading way.
-/

namespace TuriMath.SymmetricHypergraph.A

variable {V : Type} [Fintype V]

/-- The automorphism group of the hypergraph `(V, E)`: permutations mapping `E` onto `E`. -/
def autGroup (E : Set (Finset V)) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ e : Finset V, e ∈ E ↔ e.map σ.toEmbedding ∈ E}
  one_mem' := by
    intro e
    show e ∈ E ↔ e.map (Equiv.refl V).toEmbedding ∈ E
    rw [Equiv.refl_toEmbedding, Finset.map_refl]
  mul_mem' := by
    intro σ τ hσ hτ e
    rw [hτ e, hσ (e.map τ.toEmbedding), Finset.map_map]
    rfl
  inv_mem' := by
    intro σ hσ e
    rw [hσ (e.map σ⁻¹.toEmbedding), Finset.map_map]
    have : (σ⁻¹.toEmbedding.trans σ.toEmbedding) = Function.Embedding.refl V := by
      ext x; simp
    rw [this, Finset.map_refl]

/-- A colouring `c` with `k` colours is proper: no edge is monochromatic. -/
def IsProperColoring (E : Set (Finset V)) {k : ℕ} (c : V → Fin k) : Prop :=
  ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-- Chromatic number `χ(H)`: least number of colours of a proper colouring (`⊤` if none). -/
noncomputable def chromaticNumber (E : Set (Finset V)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ c : V → Fin k, IsProperColoring E c), (k : ℕ∞)

/-- `I` is independent: it contains no edge. -/
def IsIndependent (E : Set (Finset V)) (I : Finset V) : Prop :=
  ∀ e ∈ E, ¬ e ⊆ I

/-- Independence number `α(H)`: largest size of an independent set. -/
noncomputable def independenceNumber (E : Set (Finset V)) : ℕ :=
  sSup {n : ℕ | ∃ I : Finset V, IsIndependent E I ∧ I.card = n}

/-- **Symmetric hypergraph theorem.**
* "H = (S, E) a hypergraph" — `V : Type`, `[Fintype V]`, `E : Set (Finset V)`.
* "symmetric: automorphism group transitive" — `MulAction.IsPretransitive (autGroup E) V`.
* "m = |S|" — `Fintype.card V`.
* "α(H)" — `independenceNumber E`; degenerate case excluded: `0 < independenceNumber E`.
* "χ(H) ≤ …" — `χ(H)` is a finite number `k` (`chromaticNumber E = k`) and
  `(k : ℝ) ≤ 1 + Real.log m / (-Real.log (1 - α / m))`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] (E : Set (Finset V)),
    MulAction.IsPretransitive (autGroup E) V →
    0 < independenceNumber E →
    ∃ k : ℕ, chromaticNumber E = k ∧
      (k : ℝ) ≤ 1 + Real.log (Fintype.card V) /
        (-Real.log (1 - (independenceNumber E : ℝ) / (Fintype.card V : ℝ)))

/-! ## Sanity section
The hypotheses (transitive automorphism group, `0 < α(H)`) hold together, for the hypergraph
on `Fin 3` whose only edge is the whole vertex set. -/

section Sanity

/-- The hypergraph on `Fin 3` with one edge `{0,1,2}` is symmetric. -/
example : MulAction.IsPretransitive (autGroup ({Finset.univ} : Set (Finset (Fin 3)))) (Fin 3) := by
  refine ⟨fun x y => ?_⟩
  refine ⟨⟨Equiv.swap x y, ?_⟩, ?_⟩
  · intro e
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro rfl; simp
    · intro h
      have := congrArg Finset.card h
      rw [Finset.card_map, Finset.card_univ] at this
      exact Finset.eq_univ_of_card _ this
  · show Equiv.swap x y x = y
    simp

/-- ... and has positive independence number (`{0}` is independent). -/
example : 0 < independenceNumber ({Finset.univ} : Set (Finset (Fin 3))) := by
  have hmem : 1 ∈ {n : ℕ | ∃ I : Finset (Fin 3),
      IsIndependent ({Finset.univ} : Set (Finset (Fin 3))) I ∧ I.card = n} := by
    refine ⟨{0}, ?_, rfl⟩
    intro e he hsub
    rw [Set.mem_singleton_iff] at he
    subst he
    have := Finset.card_le_card hsub
    simp at this
  have hbdd : BddAbove {n : ℕ | ∃ I : Finset (Fin 3),
      IsIndependent ({Finset.univ} : Set (Finset (Fin 3))) I ∧ I.card = n} := by
    refine ⟨3, ?_⟩
    rintro n ⟨I, -, rfl⟩
    simpa using Finset.card_le_univ I
  exact lt_of_lt_of_le Nat.zero_lt_one (le_csSup hbdd hmem)

end Sanity

end TuriMath.SymmetricHypergraph.A

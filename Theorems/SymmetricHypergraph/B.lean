import Mathlib

/-!
# Symmetric hypergraph theorem — statement B (Gauss, blind)

Source (Wikipedia, "Symmetric hypergraph theorem"; Graham–Rothschild–Spencer, *Ramsey Theory*, 2nd ed.):
for a symmetric hypergraph `H = (S, E)` with `m = |S|`,
`χ(H) ≤ 1 + ln m / (−ln(1 − α(H)/m))`.

## Mapping, quote → Lean (one line each)
* "hypergraph H = (S, E)", `m = |S|`      → vertex set `Fin m`, edges `E : Finset (Finset (Fin m))`.
* "automorphism"                         → `σ : Equiv.Perm (Fin m)` with `e ∈ E ↔ e.image σ ∈ E` for every `e`.
* "automorphism group is transitive"     → `∀ x y, ∃ σ` automorphism with `σ x = y`.
* "α(H), the independence number"        → a number `a` such that some `I` with no edge `e ⊆ I` has `I.card = a`,
                                           and every such set has `card ≤ a` (so `a` is the maximum).
* "χ(H) ≤ bound"                         → some `k : ℕ` with `(k : ℝ) ≤ bound` and a colouring `c : Fin m → Fin k`
                                           with no monochromatic edge (each edge has `u, v` with `c u ≠ c v`).
                                           Equivalent to `χ ≤ bound`: take `k = χ`, or note `χ ≤ k`.
* "ln", "1 + ln m / (−ln(1 − α/m))"      → `Real.log`, `1 + Real.log m / (-Real.log (1 - (a : ℝ) / m))` in `ℝ`.

## Degenerate cases (decisions)
* **An edge with at most one vertex** (incl. the empty edge). Such an edge can never be non-monochromatic, so no
  proper colouring exists; by transitivity (for `m ≥ 1`) this is exactly the case `α(H) = 0`, where the source's
  right-hand side divides by `−ln 1 = 0`. The quote has no meaning here, so it is excluded by the hypothesis
  `∀ e ∈ E, 2 ≤ e.card`. For `m ≥ 1` this hypothesis is *equivalent* to `α(H) ≥ 1`; it excludes no other case.
* **`α(H) = m`** (only possible when `E = ∅`). Then `1 − α/m = 0`; the real-analysis reading gives `−ln 0 = +∞`
  and the bound `1`. Lean's `Real.log 0 = 0` and `x / 0 = 0` also give `1`. Kept, no hypothesis.
* **`m = 0`.** Then `E = ∅` (the empty edge is excluded above), `a = 0`, Lean's right-hand side is `1`,
  and `k = 0` colours suffice. Kept, no hypothesis.
-/

namespace TuriMath.SymmetricHypergraph.B

/-- The symmetric hypergraph theorem, elementary form on vertex set `Fin m`. -/
def Statement : Prop :=
  ∀ (m : ℕ) (E : Finset (Finset (Fin m))),
    -- every edge has at least two vertices (excludes only the degenerate `α = 0` case, see above)
    (∀ e ∈ E, 2 ≤ e.card) →
    -- symmetric: the automorphisms act transitively on the vertices
    (∀ x y : Fin m, ∃ σ : Equiv.Perm (Fin m),
        (∀ e : Finset (Fin m), e ∈ E ↔ e.image σ ∈ E) ∧ σ x = y) →
    -- `a` is the independence number
    ∀ a : ℕ,
      (∃ I : Finset (Fin m), (∀ e ∈ E, ¬ e ⊆ I) ∧ I.card = a) →
      (∀ J : Finset (Fin m), (∀ e ∈ E, ¬ e ⊆ J) → J.card ≤ a) →
    -- χ(H) ≤ 1 + ln m / (−ln(1 − a/m))
    ∃ k : ℕ, (k : ℝ) ≤ 1 + Real.log m / (-Real.log (1 - (a : ℝ) / m)) ∧
      ∃ c : Fin m → Fin k, ∀ e ∈ E, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-! ## Sanity section: the hypotheses can all hold at once -/

/-- The single edge `{0, 1}` on two vertices (the graph `K₂`). -/
def K2 : Finset (Finset (Fin 2)) := {{0, 1}}

example : ∀ e ∈ K2, 2 ≤ e.card := by decide

example : ∀ x y : Fin 2, ∃ σ : Equiv.Perm (Fin 2),
    (∀ e : Finset (Fin 2), e ∈ K2 ↔ e.image σ ∈ K2) ∧ σ x = y := by
  intro x y
  by_cases h : x = y
  · exact ⟨1, by decide, by simp [h]⟩
  · refine ⟨Equiv.swap 0 1, by decide, ?_⟩
    revert x y; decide

/-- `α(K₂) = 1`: `{0}` is independent ... -/
example : ∃ I : Finset (Fin 2), (∀ e ∈ K2, ¬ e ⊆ I) ∧ I.card = 1 := ⟨{0}, by decide, rfl⟩

/-- ... and no independent set is bigger. -/
example : ∀ J : Finset (Fin 2), (∀ e ∈ K2, ¬ e ⊆ J) → J.card ≤ 1 := by decide

/-! ## Concrete checks of the conclusion -/

/-- `K₂`, `m = 2`, `α = 1`: bound is `1 + ln 2 / (−ln (1/2)) = 2`, and `χ = 2` meets it. -/
example : ∃ k : ℕ, (k : ℝ) ≤ 1 + Real.log (2 : ℕ) / (-Real.log (1 - ((1 : ℕ) : ℝ) / (2 : ℕ))) ∧
    ∃ c : Fin 2 → Fin k, ∀ e ∈ K2, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
  refine ⟨2, ?_, id, by decide⟩
  have h2 : Real.log 2 ≠ 0 := by positivity
  have : (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
  push_cast
  rw [this, Real.log_inv, neg_neg, div_self h2]
  norm_num

/-- No edges on 3 vertices: `α = m = 3`, Lean's bound is `1`, and one colour suffices. -/
example : ∃ k : ℕ, (k : ℝ) ≤ 1 + Real.log (3 : ℕ) / (-Real.log (1 - ((3 : ℕ) : ℝ) / (3 : ℕ))) ∧
    ∃ c : Fin 3 → Fin k, ∀ e ∈ (∅ : Finset (Finset (Fin 3))), ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v :=
  ⟨1, by norm_num, fun _ => 0, by simp⟩

/-- `m = 5`, `α = 1` (complete graph `K₅`, 2-uniform): the bound `1 + ln 5 / ln (5/4) ≈ 8.2`
admits the 5-colouring by identity. Here we just check `5 ≤ bound`. -/
example : (5 : ℝ) ≤ 1 + Real.log (5 : ℕ) / (-Real.log (1 - ((1 : ℕ) : ℝ) / (5 : ℕ))) := by
  have h1 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
  push_cast
  rw [h1, ← Real.log_inv, inv_div]
  have hpos : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  -- ln (5/4) ≤ 1/4 < ln 5 / 4, since ln 5 > 1
  have hle : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h5 : 1 < Real.log (5 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have h4 : (4 : ℝ) ≤ Real.log 5 / Real.log (5 / 4) := by
    rw [le_div_iff₀ hpos]; linarith
  linarith

end TuriMath.SymmetricHypergraph.B

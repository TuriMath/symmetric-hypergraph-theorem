import Theorems.SymmetricHypergraph.A
import Theorems.SymmetricHypergraph.B

/-!
# Symmetric hypergraph theorem: A ↔ B

Matching of the two statements (no proof of the theorem itself is used):
* A is over an arbitrary finite type `V` and `E : Set (Finset V)`; B over `Fin m` and a `Finset`.
  We transport along `Fintype.equivFin` (one direction) or `Equiv.refl` (other direction).
* A has `0 < α`; B has "every edge has ≥ 2 vertices". With transitivity and a nonempty independent
  set these agree (`two_le_card`); conversely edges ≥ 2 makes singletons independent.
* A's `χ = k` versus B's "colouring with `k` colours": `chrom_exists`, `chrom_le`.
* A's `sSup` independence number versus B's max-witness `a`: `alpha_eq`.
* `m = 0`: A is vacuous there (`α = 0`), B is trivially true (`E = ∅`, `k = 0`).
-/

namespace TuriMath.SymmetricHypergraph

open Finset

section Lemmas
variable {V : Type}

section
variable [Fintype V]

lemma two_le_card (E : Set (Finset V)) (hT : MulAction.IsPretransitive (A.autGroup E) V)
    (I : Finset V) (hI : A.IsIndependent E I) (x : V) (hx : x ∈ I) :
    ∀ e ∈ E, 2 ≤ e.card := by
  intro e he
  by_contra h
  push Not at h
  have h' : e.card = 0 ∨ e.card = 1 := by omega
  rcases h' with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    exact hI _ he (Finset.empty_subset _)
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.1 h1
    obtain ⟨⟨σ, hσ⟩, hy⟩ := MulAction.exists_smul_eq (A.autGroup E) y x
    have hy' : σ y = x := hy
    refine hI _ ((hσ {y}).1 he) ?_
    intro z hz
    simp only [Finset.mem_map, Finset.mem_singleton] at hz
    obtain ⟨w, rfl, rfl⟩ := hz
    simpa [hy'] using hx

lemma alpha_bdd (E : Set (Finset V)) :
    BddAbove {n : ℕ | ∃ I : Finset V, A.IsIndependent E I ∧ I.card = n} := by
  refine ⟨Fintype.card V, ?_⟩
  rintro n ⟨I, -, rfl⟩
  exact Finset.card_le_univ I

lemma alpha_eq (E : Set (Finset V)) (a : ℕ)
    (h1 : ∃ I : Finset V, A.IsIndependent E I ∧ I.card = a)
    (h2 : ∀ J : Finset V, A.IsIndependent E J → J.card ≤ a) :
    A.independenceNumber E = a := by
  apply le_antisymm
  · exact csSup_le (by obtain ⟨I, hI, h⟩ := h1; exact ⟨_, I, hI, rfl⟩) (by rintro n ⟨J, hJ, rfl⟩; exact h2 J hJ)
  · obtain ⟨I, hI, rfl⟩ := h1
    exact le_csSup (alpha_bdd E) ⟨I, hI, rfl⟩

end

lemma chrom_exists (E : Set (Finset V)) (k : ℕ) (h : A.chromaticNumber E = k) :
    ∃ c : V → Fin k, A.IsProperColoring E c := by
  have h1 : A.chromaticNumber E < ((k + 1 : ℕ) : ℕ∞) := by
    rw [h]; exact_mod_cast Nat.lt_succ_self k
  unfold A.chromaticNumber at h1
  rw [iInf_lt_iff] at h1
  obtain ⟨k', hk'⟩ := h1
  rw [iInf_lt_iff] at hk'
  obtain ⟨⟨c, hc⟩, hlt⟩ := hk'
  have hle : k' ≤ k := by
    have : (k' : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := hlt
    have := Nat.cast_lt.1 this
    omega
  refine ⟨fun v => Fin.castLE hle (c v), fun e he => ?_⟩
  obtain ⟨u, hu, v, hv, hne⟩ := hc e he
  exact ⟨u, hu, v, hv, fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))⟩

lemma chrom_le (E : Set (Finset V)) (k : ℕ) (c : V → Fin k) (hc : A.IsProperColoring E c) :
    ∃ k0 : ℕ, A.chromaticNumber E = k0 ∧ k0 ≤ k := by
  have hle : A.chromaticNumber E ≤ k := by
    unfold A.chromaticNumber
    exact iInf₂_le k ⟨c, hc⟩
  have hne : A.chromaticNumber E ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hle
  obtain ⟨k0, hk0⟩ := ENat.ne_top_iff_exists.1 hne
  exact ⟨k0, hk0.symm, by rw [← hk0] at hle; exact_mod_cast hle⟩

end Lemmas

lemma map_symm_map {V W : Type} (φ : V ≃ W) (J : Finset W) :
    (J.map φ.symm.toEmbedding).map φ.toEmbedding = J := by
  ext z; simp

lemma map_map_symm {V W : Type} (φ : V ≃ W) (J : Finset V) :
    (J.map φ.toEmbedding).map φ.symm.toEmbedding = J := by
  ext z; simp

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B
    intro hA m E hedge htr a hI hmax
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hE : E = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        have := hedge e he
        have h0 : e = ∅ := Finset.eq_empty_of_forall_notMem fun x => x.elim0
        subst h0; simp at this
      subst hE
      refine ⟨0, ?_, fun _ => Fin.elim0 (by assumption), by simp⟩
      simp
    · obtain ⟨x0, hx0⟩ : ∃ x : Fin m, True := ⟨⟨0, hm⟩, trivial⟩
      have hpre : MulAction.IsPretransitive (A.autGroup (↑E : Set (Finset (Fin m)))) (Fin m) := by
        refine ⟨fun x y => ?_⟩
        obtain ⟨σ, hσ, hxy⟩ := htr x y
        refine ⟨⟨σ, fun e => ?_⟩, hxy⟩
        rw [Finset.mem_coe, Finset.mem_coe, hσ e, Finset.map_eq_image]
        rfl
      have hα : A.independenceNumber (↑E : Set (Finset (Fin m))) = a :=
        alpha_eq _ a hI (fun J hJ => hmax J hJ)
      have hpos : 0 < A.independenceNumber (↑E : Set (Finset (Fin m))) := by
        rw [hα]
        have h1 : ({⟨0, hm⟩} : Finset (Fin m)).card ≤ a := by
          apply hmax
          intro e he hsub
          have := Finset.card_le_card hsub
          have := hedge e he
          simp at *
          omega
        have h2 := h1
        simp at h2
        omega
      obtain ⟨k, hk, hb⟩ := hA (Fin m) _ hpre hpos
      rw [hα, Fintype.card_fin] at hb
      obtain ⟨c, hc⟩ := chrom_exists _ k hk
      exact ⟨k, hb, c, fun e he => hc e he⟩
  · -- B → A
    intro hB V _ E hT hpos
    classical
    let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let E' : Finset (Finset (Fin (Fintype.card V))) :=
      Finset.univ.filter (fun f => f.map φ.symm.toEmbedding ∈ E)
    have hE : ∀ f, f ∈ E' ↔ f.map φ.symm.toEmbedding ∈ E := by intro f; simp [E']
    have hind : ∀ J : Finset (Fin (Fintype.card V)),
        (∀ e ∈ E', ¬ e ⊆ J) ↔ A.IsIndependent E (J.map φ.symm.toEmbedding) := by
      intro J
      constructor
      · intro h e he hsub
        refine h (e.map φ.toEmbedding) ((hE _).2 (by rwa [map_map_symm])) ?_
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
        obtain ⟨u, hu, hu'⟩ := Finset.mem_map.1 (hsub hw)
        simpa [← hu'] using hu
      · intro h e he hsub
        refine h _ ((hE e).1 he) ?_
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
        exact Finset.mem_map_of_mem _ (hsub hw)
    set a := A.independenceNumber E with ha
    obtain ⟨I, hI, hIc⟩ : ∃ I : Finset V, A.IsIndependent E I ∧ I.card = a := by
      have hne : {n : ℕ | ∃ I : Finset V, A.IsIndependent E I ∧ I.card = n}.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [ha, A.independenceNumber, hne] at hpos
        simp at hpos
      exact Nat.sSup_mem hne (alpha_bdd E)
    have hIpos : 0 < I.card := by rw [hIc]; exact hpos
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hIpos
    have hedge := two_le_card E hT I hI x hx
    have htr : ∀ x y : Fin (Fintype.card V), ∃ σ : Equiv.Perm (Fin (Fintype.card V)),
        (∀ e : Finset (Fin (Fintype.card V)), e ∈ E' ↔ e.image σ ∈ E') ∧ σ x = y := by
      intro x y
      obtain ⟨⟨σ, hσ⟩, hxy⟩ := MulAction.exists_smul_eq (A.autGroup E) (φ.symm x) (φ.symm y)
      have hxy' : σ (φ.symm x) = φ.symm y := hxy
      refine ⟨φ.symm.trans (σ.trans φ), fun e => ?_, by simp [hxy']⟩
      rw [hE, hE, hσ]
      have : (e.image (φ.symm.trans (σ.trans φ))).map φ.symm.toEmbedding
          = (e.map φ.symm.toEmbedding).map σ.toEmbedding := by
        ext z
        simp
        constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro h; exact ⟨φ (σ.symm z), h, by simp⟩
      rw [this]
    obtain ⟨k, hk, c, hc⟩ := hB (Fintype.card V) E' (fun e he => by
        have := hedge _ ((hE e).1 he)
        simpa using this) htr a
      ⟨I.map φ.toEmbedding, (hind _).2 (by rwa [map_map_symm]), by simp [hIc]⟩
      (fun J hJ => by
        have := le_csSup (alpha_bdd E) ⟨J.map φ.symm.toEmbedding, (hind J).1 hJ, rfl⟩
        show J.card ≤ A.independenceNumber E
        simpa [A.independenceNumber] using this)
    obtain ⟨k0, hk0, hle⟩ := chrom_le E k (fun v => c (φ v)) (by
      intro e he
      obtain ⟨u, hu, v, hv, hne⟩ := hc (e.map φ.toEmbedding) ((hE _).2 (by rwa [map_map_symm]))
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      exact ⟨u', hu', v', hv', hne⟩)
    exact ⟨k0, hk0, le_trans (by exact_mod_cast hle) hk⟩

end TuriMath.SymmetricHypergraph

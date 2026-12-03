import Theorems.SymmetricHypergraph.Equiv

/-!
# Symmetric hypergraph theorem: proof

Greedy cover by automorphic images of a largest independent set `I` (`α = |I|`, `q = 1 - α/m`):
* `avg`: for a transitive finite group, some `g` has `|g I ∩ U| ≥ |I||U|/m` (double counting).
* `cover`: after `n` greedy steps at most `m q^n` vertices are uncovered.
* choose `k = ⌊L⌋ + 1`, `L = ln m / (-ln q)`, so `m q^k < 1`; the `k` images cover `V` and each is
  independent, so colouring by "an image containing `v`" is proper.
-/

namespace TuriMath.SymmetricHypergraph

open Finset

variable {V : Type} [Fintype V]

lemma avg [DecidableEq V] (G : Subgroup (Equiv.Perm V)) [Fintype G]
    (hT : MulAction.IsPretransitive G V) (I U : Finset V) :
    ∃ g : G, I.card * U.card ≤
      Fintype.card V * (I.filter (fun x => (g : Equiv.Perm V) x ∈ U)).card := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x0⟩⟩
  · refine ⟨1, ?_⟩
    have : I = ∅ := Finset.eq_empty_of_forall_notMem fun x => (hV.false x).elim
    simp [this]
  set f : V → ℕ := fun x => (Finset.univ.filter (fun g : G => (g : Equiv.Perm V) x ∈ U)).card
    with hf
  have hconst : ∀ x y, f x = f y := by
    intro x y
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G y x
    have hh' : (h : Equiv.Perm V) y = x := hh
    refine Finset.card_nbij' (fun g => g * h) (fun g => g * h⁻¹) ?_ ?_ ?_ ?_
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      simpa [Equiv.Perm.mul_apply, hh'] using hg
    · intro g hg
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      have : (h : Equiv.Perm V).symm x = y := by rw [Equiv.symm_apply_eq]; exact hh'.symm
      simpa [Equiv.Perm.mul_apply, this] using hg
    · intro g _; simp
    · intro g _; simp
  have hsum : Fintype.card V * f x0 = Fintype.card G * U.card := by
    have h1 : ∑ x : V, f x = ∑ g : G, U.card := by
      simp only [hf, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.card_filter]
      have : (Finset.univ.filter (fun x : V => (g : Equiv.Perm V) x ∈ U)) =
          U.map (g : Equiv.Perm V).symm.toEmbedding := by
        ext x; simp [Finset.mem_map_equiv]
      rw [this, Finset.card_map]
    have h2 : ∑ x : V, f x = Fintype.card V * f x0 := by
      rw [Finset.sum_congr rfl (fun x _ => hconst x x0)]; simp
    rw [← h2, h1]; simp
  by_contra hcon
  push Not at hcon
  have hlt : ∑ g : G, Fintype.card V * (I.filter (fun x => (g : Equiv.Perm V) x ∈ U)).card
      < ∑ g : G, I.card * U.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hcon g)
  have hI : ∑ g : G, (I.filter (fun x => (g : Equiv.Perm V) x ∈ U)).card = I.card * f x0 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x _ => ?_ : ∀ x ∈ I, _ = f x0)]
    · simp
    · rw [← Finset.card_filter]; exact hconst x x0
  rw [← Finset.mul_sum, hI] at hlt
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
  have : Fintype.card V * (I.card * f x0) = I.card * (Fintype.card G * U.card) := by
    rw [← hsum]; ring
  nlinarith


open Classical in
lemma cover (E : Set (Finset V)) (hT : MulAction.IsPretransitive (A.autGroup E) V)
    (I : Finset V) (hI : 0 < I.card) (n : ℕ) :
    ∃ l : List (A.autGroup E), l.length = n ∧
      ((Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v)).card : ℝ)
        ≤ Fintype.card V * (1 - (I.card : ℝ) / Fintype.card V) ^ n := by
  have : Fintype (A.autGroup E) := Fintype.ofFinite _
  have hm : 0 < Fintype.card V := by
    obtain ⟨x, _⟩ := Finset.card_pos.1 hI
    exact Fintype.card_pos_iff.2 ⟨x⟩
  have hmR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hm
  have hαm : (I.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ I
  have hq0 : 0 ≤ 1 - (I.card : ℝ) / Fintype.card V := by
    rw [sub_nonneg, div_le_one hmR]; exact hαm
  induction n with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    obtain ⟨l, hl, hU⟩ := ih
    generalize hUdef : Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v) = U at hU
    have hU' : (U.card : ℝ) ≤ Fintype.card V * (1 - (I.card : ℝ) / Fintype.card V) ^ n := by
      rw [← hUdef]; convert hU
    obtain ⟨g, hg⟩ := avg (A.autGroup E) hT I U
    refine ⟨g :: l, by simp [hl], ?_⟩
    have hsplit : (Finset.univ.filter (fun v : V => ∀ g' ∈ g :: l, ∀ x ∈ I,
        (g' : Equiv.Perm V) x ≠ v)) = U.filter (fun v => ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v) := by
      ext v; simp [← hUdef, and_comm]
    have himg : U.filter (fun v => ¬ ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v) =
        (I.filter (fun x => (g : Equiv.Perm V) x ∈ U)).image (g : Equiv.Perm V) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hv, hn⟩
        push Not at hn
        obtain ⟨x, hx, rfl⟩ := hn
        exact ⟨x, ⟨hx, hv⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
        exact ⟨hv, by push Not; exact ⟨x, hx, rfl⟩⟩
    have hcard := Finset.card_filter_add_card_filter_not (s := U)
      (fun v => ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v)
    rw [himg, Finset.card_image_of_injective _ (g : Equiv.Perm V).injective] at hcard
    set c := (I.filter (fun x => (g : Equiv.Perm V) x ∈ U)).card
    set u := (U.filter (fun v => ∀ x ∈ I, (g : Equiv.Perm V) x ≠ v)).card
    have hcardR : (u : ℝ) + c = U.card := by exact_mod_cast hcard
    have hgR : (I.card : ℝ) * U.card ≤ Fintype.card V * c := by exact_mod_cast hg
    have h1 : (u : ℝ) ≤ U.card * (1 - (I.card : ℝ) / Fintype.card V) := by
      have : (I.card : ℝ) / Fintype.card V * U.card ≤ c := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hmR]; linarith
      nlinarith
    have final : (u : ℝ) ≤ Fintype.card V * (1 - (I.card : ℝ) / Fintype.card V) ^ (n + 1) := by
     calc (u : ℝ) ≤ U.card * (1 - (I.card : ℝ) / Fintype.card V) := h1
      _ ≤ (Fintype.card V * (1 - (I.card : ℝ) / Fintype.card V) ^ n) *
            (1 - (I.card : ℝ) / Fintype.card V) := mul_le_mul_of_nonneg_right hU' hq0
      _ = Fintype.card V * (1 - (I.card : ℝ) / Fintype.card V) ^ (n + 1) := by ring
    have hsc := congrArg Finset.card hsplit
    convert final using 2
    exact_mod_cast hsc


lemma img_indep (E : Set (Finset V)) (σ : Equiv.Perm V) (hσ : σ ∈ A.autGroup E)
    (I : Finset V) (hI : A.IsIndependent E I) :
    A.IsIndependent E (I.map σ.toEmbedding) := by
  intro e he hsub
  have hinv : σ⁻¹ ∈ A.autGroup E := inv_mem hσ
  refine hI _ ((hinv e).1 he) ?_
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hz
  obtain ⟨x, hx, hxw⟩ := Finset.mem_map.1 (hsub hw)
  have hxw' : σ x = w := hxw
  rw [← hxw']
  simpa using hx

theorem main : A.Statement := by
  classical
  intro V _ E hT hpos
  obtain ⟨I, hI, hIc⟩ : ∃ I : Finset V, A.IsIndependent E I ∧ I.card = A.independenceNumber E := by
    have hne : {n : ℕ | ∃ I : Finset V, A.IsIndependent E I ∧ I.card = n}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [A.independenceNumber, hne] at hpos
      simp at hpos
    exact Nat.sSup_mem hne (alpha_bdd E)
  rw [← hIc] at hpos ⊢
  obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
  have hedge := two_le_card E hT I hI x hx
  have hm : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨x⟩
  have hmR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hm
  rcases lt_or_eq_of_le (Finset.card_le_univ I) with hlt | heq
  · -- main case 0 < α < m
    set q : ℝ := 1 - (I.card : ℝ) / Fintype.card V with hq
    have hαR : (0 : ℝ) < I.card := by exact_mod_cast hpos
    have hαmR : (I.card : ℝ) < Fintype.card V := by exact_mod_cast hlt
    have hq0 : 0 < q := by
      rw [hq, sub_pos, div_lt_one hmR]; exact hαmR
    have hq1 : q < 1 := by
      rw [hq]; have : 0 < (I.card : ℝ) / Fintype.card V := div_pos hαR hmR; linarith
    have hlogq : 0 < -Real.log q := neg_pos.2 (Real.log_neg hq0 hq1)
    set L : ℝ := Real.log (Fintype.card V) / (-Real.log q) with hL
    have hm1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hm
    have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hm1) hlogq.le
    set k : ℕ := ⌊L⌋₊ + 1 with hk
    have hkL : L < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one L
    have hkle : (k : ℝ) ≤ 1 + L := by
      rw [hk]; push_cast; linarith [Nat.floor_le hL0]
    have hsmall : (Fintype.card V : ℝ) * q ^ k < 1 := by
      have hpos' : 0 < (Fintype.card V : ℝ) * q ^ k := by positivity
      rw [← Real.log_neg_iff hpos', Real.log_mul hmR.ne' (pow_pos hq0 k).ne', Real.log_pow]
      have : Real.log (Fintype.card V) < k * (-Real.log q) := by
        rw [hL, div_lt_iff₀ hlogq] at hkL; exact hkL
      linarith
    obtain ⟨l, hl, hU⟩ := cover E hT I hpos k
    have hU0 : (Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I,
        (g : Equiv.Perm V) x ≠ v)).card = 0 := by
      have : ((Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I,
        (g : Equiv.Perm V) x ≠ v)).card : ℝ) < 1 := lt_of_le_of_lt hU hsmall
      have h2 : (Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I,
        (g : Equiv.Perm V) x ≠ v)).card < 1 := by exact_mod_cast this
      omega
    have hcov : ∀ v : V, ∃ i : Fin l.length, ∃ x ∈ I, ((l.get i : A.autGroup E) : Equiv.Perm V) x = v := by
      intro v
      by_contra hno
      push Not at hno
      have hmem : v ∈ Finset.univ.filter (fun v : V => ∀ g ∈ l, ∀ x ∈ I,
          (g : Equiv.Perm V) x ≠ v) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro g hg x hx
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hg
        subst hi
        exact hno i x hx
      rw [Finset.card_eq_zero] at hU0
      rw [hU0] at hmem
      simp at hmem
    choose c hc using hcov
    have hproper : A.IsProperColoring E c := by
      intro e he
      by_contra h
      push Not at h
      have hne := hedge e he
      obtain ⟨u0, hu0⟩ := Finset.card_pos.1 (by omega : 0 < e.card)
      have hind := img_indep E ((l.get (c u0) : A.autGroup E) : Equiv.Perm V)
        (l.get (c u0)).2 I hI
      refine hind e he ?_
      intro u hu
      have hcu : c u = c u0 := h u hu u0 hu0
      obtain ⟨y, hy, hyu⟩ := hc u
      rw [hcu] at hyu
      exact Finset.mem_map.2 ⟨y, hy, hyu⟩
    have hl' : l.length = k := hl
    obtain ⟨k0, hk0, hle⟩ := chrom_le E l.length c hproper
    refine ⟨k0, hk0, ?_⟩
    have : (k0 : ℝ) ≤ k := by rw [← hl']; exact_mod_cast hle
    linarith
  · -- α = m: no edges
    have huniv : I = Finset.univ := Finset.eq_univ_of_card I heq
    have hnoE : ∀ e ∈ E, False := fun e he => hI e he (by rw [huniv]; exact Finset.subset_univ e)
    have hproper : A.IsProperColoring E (fun _ : V => (0 : Fin 1)) := fun e he => (hnoE e he).elim
    obtain ⟨k0, hk0, hle⟩ := chrom_le E 1 _ hproper
    refine ⟨k0, hk0, ?_⟩
    have : (k0 : ℝ) ≤ 1 := by exact_mod_cast hle
    have h1 : (1 : ℝ) - (I.card : ℝ) / Fintype.card V = 0 := by
      rw [heq, div_self hmR.ne']; norm_num
    simp [h1]
    linarith

end TuriMath.SymmetricHypergraph

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Arxiv1701_04472.Defs

/-!
# Proofs refuting Conjecture 9 of arXiv:1701.04472v1

The 14-uniform primitive morphism `archH = φ₂ ∘ μ` (`0 ↦ 01101101001001`, `1 ↦ 10010010110110`)
has fixed point `archWord = H^ω(0)` that is aperiodic, binary generalized pseudostandard with
directive bi-sequence `(0 1^ω, E (R R E R E E R E)^ω)`, not standard Sturmian, and not fixed by
`φ_k` for any `k ≥ 1`, refuting Conjecture 9 of Dvořáková and Velká (`arXiv:1701.04472v1`, p. 6;
*Integers* 18 (2018), #A21, Conjecture 1).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace Arxiv1701_04472

/-! ### Word, prefix, and uniform morphism helpers -/

private lemma length_le_of_prefix {w q : List Bool} (h : List.IsPrefix w q) :
    w.length ≤ q.length := by
  obtain ⟨t, rfl⟩ := h
  rw [List.length_append]
  exact Nat.le_add_right _ _

private lemma pre_length (u : ℕ → Bool) (n : ℕ) : (pre u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private lemma pre_getElem (u : ℕ → Bool) :
    ∀ (n i : ℕ) (h : i < (pre u n).length), (pre u n)[i] = u i := by
  intro n
  induction n with
  | zero => intro i h; simp [pre] at h
  | succ n ih =>
    intro i h
    have hl : (pre u n).length = n := pre_length u n
    simp only [pre] at h ⊢
    rw [List.getElem_append]
    split_ifs with hi
    · exact ih i hi
    · have : i = n := by simp [hl] at h hi; omega
      subst this
      simp [hl]

private lemma isPrefixOf_iff (w : List Bool) (u : ℕ → Bool) :
    IsPrefixOf w u ↔ ∀ (i : ℕ) (h : i < w.length), w[i] = u i := by
  constructor
  · intro hw i h
    have hw' : w = pre u w.length := hw
    rw [List.getElem_of_eq hw' h, pre_getElem]
  · intro h
    apply List.ext_getElem
    · rw [pre_length]
    · intro i h1 h2
      rw [h i h1, pre_getElem]

private lemma isPrefixOf_of_isPrefix {w v : List Bool} {u : ℕ → Bool}
    (hwv : List.IsPrefix w v) (hv : IsPrefixOf v u) : IsPrefixOf w u := by
  rw [isPrefixOf_iff] at hv ⊢
  intro i h
  obtain ⟨t, rfl⟩ := hwv
  rw [← hv i (by simp; omega)]
  simp [List.getElem_append_left h]

private lemma applyMorphism_append (f : Bool → List Bool) (a b : List Bool) :
    applyMorphism f (a ++ b) = applyMorphism f a ++ applyMorphism f b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [applyMorphism, ih]

private lemma applyMorphism_singleton (f : Bool → List Bool) (a : Bool) :
    applyMorphism f [a] = f a := by
  simp [applyMorphism]

private lemma wordPow_length (v : List Bool) (k : ℕ) :
    (wordPow v k).length = v.length * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordPow, ih, Nat.mul_succ]; omega

private lemma phi_length (k : ℕ) (a : Bool) : (phi k a).length = 3 * k + 1 := by
  cases a <;> simp [phi, wordPow_length]

private lemma applyMorphism_length_uniform (f : Bool → List Bool) (L : ℕ)
    (hf : ∀ a, (f a).length = L) (w : List Bool) :
    (applyMorphism f w).length = L * w.length := by
  induction w with
  | nil => simp [applyMorphism]
  | cons a w ih =>
    simp [applyMorphism, ih, hf, Nat.mul_succ]
    omega

private lemma applyMorphism_uniform_pre_getElem (f : Bool → List Bool) (L : ℕ)
    (hf : ∀ a, (f a).length = L) (u : ℕ → Bool) :
    ∀ (n q j : ℕ) (hq : q < n) (hj : j < L),
      (applyMorphism f (pre u n))[L * q + j]'(by
        rw [applyMorphism_length_uniform f L hf, pre_length]
        have : L * q + L ≤ L * n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L hq
        omega) =
      (f (u q))[j]'(by rw [hf]; exact hj) := by
  intro n
  induction n with
  | zero => intro q j hq; omega
  | succ n ih =>
    intro q j hq hj
    have hlen : (applyMorphism f (pre u n)).length = L * n := by
      rw [applyMorphism_length_uniform f L hf, pre_length]
    simp only [pre, applyMorphism_append, applyMorphism_singleton]
    rw [List.getElem_append]
    split_ifs with h
    · exact ih q j (by
        rcases Nat.lt_or_ge q n with h' | h'
        · exact h'
        · exfalso
          have : L * n ≤ L * q := Nat.mul_le_mul_left L h'
          omega) hj
    · have hqn : q = n := by
        rcases Nat.lt_or_ge q n with h' | h'
        · exfalso
          have : L * q + L ≤ L * n := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left L h'
          omega
        · omega
      subst hqn
      simp [hlen]

private lemma isFixedPoint_uniform_iff (f : Bool → List Bool) (L : ℕ) (hL : 0 < L)
    (hf : ∀ a, (f a).length = L) (u : ℕ → Bool) :
    IsFixedPoint f u ↔
      ∀ (q j : ℕ) (hj : j < L), u (L * q + j) = (f (u q))[j]'(by
        rw [hf]; exact hj) := by
  constructor
  · rintro ⟨hpre, -⟩ q j hj
    have h := (isPrefixOf_iff _ u).1 (hpre (q + 1)) (L * q + j) (by
      rw [applyMorphism_length_uniform f L hf, pre_length, Nat.mul_succ]
      omega)
    rw [← h, applyMorphism_uniform_pre_getElem f L hf u (q + 1) q j
      (Nat.lt_succ_self q) hj]
  · intro h
    refine ⟨fun n => ?_, fun m => ⟨m, ?_⟩⟩
    · rw [isPrefixOf_iff]
      intro i hi
      rw [applyMorphism_length_uniform f L hf, pre_length] at hi
      have hdecomp : L * (i / L) + i % L = i := Nat.div_add_mod i L
      have hq : i / L < n := by
        rw [Nat.div_lt_iff_lt_mul hL]; rw [Nat.mul_comm] at hi; exact hi
      have hj : i % L < L := Nat.mod_lt i hL
      have := applyMorphism_uniform_pre_getElem f L hf u n (i / L) (i % L)
        hq hj
      simp only [hdecomp] at this
      rw [this, ← h (i / L) (i % L) hj, hdecomp]
    · rw [applyMorphism_length_uniform f L hf, pre_length]
      exact Nat.le_mul_of_pos_left m hL

private lemma isFixedPoint_phi_iff (k : ℕ) (u : ℕ → Bool) :
    IsFixedPoint (phi k) u ↔
      ∀ (q j : ℕ) (hj : j < 3 * k + 1),
        u ((3 * k + 1) * q + j) = (phi k (u q))[j]'(by
          rw [phi_length]; exact hj) :=
  isFixedPoint_uniform_iff (phi k) (3 * k + 1) (Nat.succ_pos _)
    (phi_length k) u

/-! ### Counterexample fixed point, primitivity, aperiodicity, and non-φ exclusion -/

private lemma arch_len (b : Bool) : (archH b).length = 14 := by cases b <;> rfl

/-- C1: The counterexample morphism `archH` is primitive (attained at `n = 1`). -/
theorem arch_primitive : IsPrimitive archH := by
  refine ⟨1, Nat.one_pos, ?_⟩
  intro a b
  cases a <;> cases b <;> decide

private lemma arch_zero : archWord 0 = false := by
  simp [archWord]

/-- C2: The infinite word `archWord` is a fixed point of `archH`. -/
theorem arch_fixed : IsFixedPoint archH archWord := by
  apply (isFixedPoint_uniform_iff archH 14 (by decide) arch_len archWord).2
  intro q j hj
  by_cases h : 14 * q + j = 0
  · have hq : q = 0 := by omega
    have hj' : j = 0 := by omega
    subst q j
    change archWord 0 = (archH (archWord 0))[0]'_
    rw [arch_zero]
    rfl
  · have hpos : 0 < 14 * q + j := Nat.pos_of_ne_zero h
    have hdig : Nat.digits 14 (14 * q + j) = j :: Nat.digits 14 q := by
      rw [Nat.digits_of_two_le_of_pos (by decide) hpos]
      have hq : (14 * q + j) / 14 = q := by omega
      have hr : (14 * q + j) % 14 = j := by omega
      rw [hq, hr]
    unfold archWord
    rw [hdig]
    dsimp only [List.foldr]
    rw [List.getElem?_eq_getElem (by rw [arch_len]; exact hj), Option.getD_some]

/-- C3: For every `n`, `archWord (14 n) = archWord n` and `archWord (14 n + 7) = !(archWord n)`. -/
theorem arch_column (n : ℕ) :
    archWord (14 * n) = archWord n ∧ archWord (14 * n + 7) = !(archWord n) := by
  have col := (isFixedPoint_uniform_iff archH 14 (by decide) arch_len archWord).1 arch_fixed n
  constructor
  · rw [← Nat.add_zero (14 * n), col 0 (by decide)]
    cases archWord n <;> rfl
  · rw [col 7 (by decide)]
    cases archWord n <;> rfl

/-- C4: The counterexample word `archWord` is aperiodic (not eventually periodic). -/
theorem arch_aperiodic : Aperiodic archWord := by
  rintro ⟨N, p, hp, hper⟩
  have descend (k : ℕ) (hk : 0 < k)
      (per : ∀ n, N ≤ n → archWord (n + k) = archWord n) : False := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have seven (n : ℕ) (hn : N ≤ n) : archWord (n + 7 * k) = archWord n := by
        have many (i : ℕ) : archWord (n + i * k) = archWord n := by
          induction i with
          | zero => simp
          | succ i hi =>
            rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), hi]
        exact many 7
      by_cases he : k % 2 = 0
      · apply ih (k / 2) (by omega) (by omega)
        intro n hn
        rw [← (arch_column (n + k / 2)).1, ← (arch_column n).1,
          show 14 * (n + k / 2) = 14 * n + 7 * k by omega, seven _ (by omega)]
      · let s := (k + 1) / 2
        have flip (n : ℕ) (hn : N ≤ n) : archWord (n + s) = !(archWord n) := by
          rw [← (arch_column (n + s)).1, show 14 * (n + s) = 14 * n + 7 + 7 * k by
            unfold s
            omega, seven _ (by omega), (arch_column n).2]
        have one (n : ℕ) (hn : N ≤ n) : archWord (n + 1) = archWord n := by
          have eq : n + 1 + k = n + s + s := by unfold s; omega
          rw [← per (n + 1) (by omega), eq, flip _ (by omega), flip n hn, Bool.not_not]
        have same (i : ℕ) : archWord (N + i) = archWord N := by
          induction i with
          | zero => rfl
          | succ i hi => rw [← Nat.add_assoc, one _ (by omega), hi]
        have bad := (same s).symm.trans (flip N (Nat.le_refl _))
        cases hw : archWord N <;> simp [hw] at bad
  exact descend p hp hper

private lemma arch_digits : archWord 1 = true ∧ archWord 2 = true ∧ archWord 5 = true ∧
    archWord 8 = false ∧ archWord 35 = false := by
  have col := (isFixedPoint_uniform_iff archH 14 (by decide) arch_len archWord).1 arch_fixed 0
  have h2 : archWord 2 = true := by
    have e := col 2 (by decide)
    rw [arch_zero] at e
    exact e
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · have e := col 1 (by decide)
    rw [arch_zero] at e
    exact e
  · have e := col 5 (by decide)
    rw [arch_zero] at e
    exact e
  · have e := col 8 (by decide)
    rw [arch_zero] at e
    exact e
  · exact (arch_column 2).2.trans (by rw [h2]; rfl)

/-- C5: The counterexample word `archWord` is not standard Sturmian. -/
theorem arch_not_sturmian : ¬ IsStandardSturmian archWord := by
  rintro ⟨_, Δ, w, w0, hc, hp⟩
  have step₁ : IsClosure Antimorphism.R [Δ 0] (w 1) := by
    simpa only [w0, List.nil_append] using hc 0
  have h1 := step₁.1.eq_of_length_le (step₁.2.2 [Δ 0] ⟨[], rfl⟩ rfl)
  have d0 : Δ 0 = false := by
    have e := (isPrefixOf_iff _ _).1 (hp 1)
    rw [← h1] at e
    exact (e 0 (by simp)).trans arch_zero
  rw [d0] at h1
  have step₂ : IsClosure Antimorphism.R [false, Δ 1] (w 2) := by
    simpa only [← h1, List.cons_append, List.nil_append] using hc 1
  have d1 : Δ 1 = true := by
    have e := (isPrefixOf_iff _ _).1 (isPrefixOf_of_isPrefix step₂.1 (hp 2))
    exact (e 1 (by simp)).trans arch_digits.1
  rw [d1] at step₂
  have hl := step₂.2.2 [false, true, false] ⟨[false], rfl⟩ rfl
  have low := length_le_of_prefix step₂.1
  have hpal := step₂.2.1
  have e : w 2 = pre archWord (w 2).length := hp 2
  rw [e] at hpal
  change (w 2).length ≤ 3 at hl
  change 2 ≤ (w 2).length at low
  rcases (show (w 2).length = 2 ∨ (w 2).length = 3 by omega) with h | h <;>
    rw [h] at hpal <;>
    simp [pre, arch_zero, arch_digits.1, arch_digits.2.1, antiApply] at hpal

/-- C6: For no integer `k ≥ 1` is `archWord` a fixed point of `φ_k`. -/
theorem arch_excludes_phi : ¬ ∃ k : ℕ, 1 ≤ k ∧ IsFixedPoint (phi k) archWord := by
  obtain ⟨d1, _, d5, d8, d35⟩ := arch_digits
  rintro ⟨k, hk, hf⟩
  have col := (isFixedPoint_phi_iff k archWord).1 hf
  match k with
  | 0 => omega
  | 1 =>
    have e := col 1 1 (by decide)
    rw [d1] at e
    exact Bool.noConfusion (d5.symm.trans (show archWord 5 = false from e))
  | 2 =>
    have e := col 5 0 (by decide)
    rw [d5] at e
    exact Bool.noConfusion (d35.symm.trans (show archWord 35 = true from e))
  | t + 3 =>
    have e := col 0 8 (by omega)
    rw [arch_zero, Nat.mul_zero] at e
    exact Bool.noConfusion (d8.symm.trans (show archWord 8 = true from e))

/-! ### Intertwining, bounded closure transport, and generalized pseudostandard generation -/

private lemma arch_overlap_test (t : Antimorphism) (x p : List Bool)
    (hx : x = p.take x.length) (hp : antiApply t p = p)
    (test : ∀ i : Fin p.length, x.length + i.val < p.length →
      x.drop i.val ≠ (antiApply t x).take (x.drop i.val).length) :
    IsClosure t x p := by
  refine ⟨List.prefix_iff_eq_take.mpr hx, hp, ?_⟩
  rintro _ ⟨z, rfl⟩ hq
  rw [List.length_append]
  apply Nat.le_of_not_gt
  intro hl
  have eq : x ++ z = antiApply t z ++ antiApply t x := by
    rw [← hq]
    cases t <;> simp [antiApply]
  have len : (antiApply t z).length = z.length := by cases t <;> simp [antiApply]
  apply test ⟨z.length, by omega⟩ hl
  apply List.prefix_iff_eq_take.mp
  refine ⟨z.drop (z.length - x.length), ?_⟩
  change x.drop z.length ++ z.drop (z.length - x.length) = antiApply t x
  rw [← List.drop_append, eq, List.drop_left' len]

private def ArchStepAt (t : Antimorphism) (x y : List Bool) : Prop :=
  y.length ≤ 2 * x.length ∧ IsClosure t (x ++ [true]) y

private lemma arch_start : IsClosure Antimorphism.E [false] (archChain 0) := by
  apply arch_overlap_test <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private lemma arch_four_at (i : ℕ) (hi : i < 4) :
    ArchStepAt (archTheta (i + 1)) (archChain i) (archChain (i + 1)) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨by decide, ?_⟩
    apply arch_overlap_test <;> decide +kernel
  · refine ⟨by decide, ?_⟩
    apply arch_overlap_test <;> decide +kernel
  · refine ⟨by decide, ?_⟩
    apply arch_overlap_test <;> decide +kernel
  · refine ⟨by decide, ?_⟩
    apply arch_overlap_test <;> decide +kernel

private lemma arch_induct_four (P : ℕ → Prop) (base : ∀ i, i < 4 → P i)
    (step : ∀ i, P i → P (i + 4)) (i : ℕ) : P i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < 4
    · exact base i hi
    · have e : i - 4 + 4 = i := by omega
      exact e ▸ step (i - 4) (ih _ (by omega))

private lemma arch_chain_prefix (i : ℕ) : IsPrefixOf (archChain i) archWord := by
  refine arch_induct_four (fun j => IsPrefixOf (archChain j) archWord) ?_ ?_ i
  · intro j hj
    have hh := arch_fixed.1 1
    rw [show pre archWord 1 = [false] by simp [pre, arch_zero],
      applyMorphism_singleton] at hh
    apply isPrefixOf_of_isPrefix _ hh
    rw [List.prefix_iff_eq_take]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · intro j hj
    change IsPrefixOf (applyMorphism archH (archChain j)) archWord
    exact (congrArg (fun x => IsPrefixOf (applyMorphism archH x) archWord) hj).mpr
      (arch_fixed.1 _)

private def act : Antimorphism → Bool → Bool
  | Antimorphism.R, b => b
  | Antimorphism.E, b => !b

private lemma anti_cat (t : Antimorphism) (u v : List Bool) :
    antiApply t (u ++ v) = antiApply t v ++ antiApply t u := by
  cases t <;> simp [antiApply]

private lemma anti_bit (t : Antimorphism) (a : Bool) : antiApply t [a] = [act t a] := by
  cases t <;> rfl

private lemma anti_len (t : Antimorphism) (u : List Bool) : (antiApply t u).length = u.length := by
  cases t <;> simp [antiApply]

private lemma anti_twice (t : Antimorphism) (u : List Bool) : antiApply t (antiApply t u) = u := by
  cases t <;> simp [antiApply, List.map_reverse, List.map_map, Function.comp_def]

private lemma reflected (t : Antimorphism) (a : Bool) (s : List Bool) :
    antiApply t ([a] ++ s ++ [true]) = [a] ++ s ++ [true] ↔
      a = act t true ∧ antiApply t s = s := by
  rw [anti_cat, anti_cat, anti_bit, anti_bit]
  change (act t true :: (antiApply t s ++ [act t a]) = a :: (s ++ [true])) ↔ _
  rw [List.cons.injEq]
  constructor
  · rintro ⟨e, h⟩
    exact ⟨e.symm, List.append_inj_left' h rfl⟩
  · rintro ⟨rfl, h⟩
    rw [h]
    cases t <;> exact ⟨rfl, rfl⟩

private lemma im_len (s : List Bool) : (applyMorphism archH s).length = 14 * s.length :=
  applyMorphism_length_uniform archH 14 arch_len s

/-- C7: Intertwining symmetry: `archH` swaps `R` and `E` on every finite binary word `s`, i.e.,
`antiApply (other t) (applyMorphism archH s) = applyMorphism archH (antiApply t s)`. -/
theorem im_anti (t : Antimorphism) (s : List Bool) :
    antiApply (other t) (applyMorphism archH s) = applyMorphism archH (antiApply t s) := by
  induction s with
  | nil => cases t <;> rfl
  | cons a s ih =>
    change antiApply (other t) (archH a ++ applyMorphism archH s) =
      applyMorphism archH (antiApply t ([a] ++ s))
    rw [anti_cat, ih, anti_cat, anti_bit]
    rw [applyMorphism_append, applyMorphism_singleton]
    have e : antiApply (other t) (archH a) = archH (act t a) := by cases t <;> cases a <;> rfl
    rw [e]

private lemma im_inj {s v : List Bool} (e : applyMorphism archH s = applyMorphism archH v) :
    s = v := by
  have len := congrArg List.length e
  rw [im_len, im_len] at len
  induction s generalizing v with
  | nil => cases v <;> simp_all
  | cons a s ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      obtain ⟨h, hs⟩ := List.append_inj
        (show archH a ++ applyMorphism archH s = archH b ++ applyMorphism archH v from e)
        ((arch_len a).trans (arch_len b).symm)
      have ab : a = b := by cases a <;> cases b <;> first | rfl | contradiction
      exact congrArg₂ List.cons ab (ih hs (by simp only [List.length_cons] at len; omega))

private lemma half_shift (a : Bool) (s v z : List Bool) (len : v.length = s.length)
    (eq : phi 2 (!a) ++ applyMorphism archH s = applyMorphism archH v ++ z) :
    ∀ b ∈ s, b = a := by
  induction s generalizing v with
  | nil => simp
  | cons b s ih =>
    cases v with
    | nil => simp at len
    | cons c v =>
      change phi 2 (!a) ++ ((phi 2 b ++ phi 2 (!b)) ++ applyMorphism archH s) =
        ((phi 2 c ++ phi 2 (!c)) ++ applyMorphism archH v) ++ z at eq
      simp only [List.append_assoc] at eq
      obtain ⟨u, eq'⟩ := List.append_inj eq (by rw [phi_length, phi_length])
      obtain ⟨w, eq''⟩ := List.append_inj eq' (by rw [phi_length, phi_length])
      have same : b = a := by cases a <;> cases b <;> cases c <;> first | rfl | contradiction
      subst b
      intro d hd
      rcases List.mem_cons.mp hd with h | h
      · exact h
      · exact ih v (Nat.succ.inj len) eq'' d h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma offset_table : ∀ (k : Fin 13) (a b c e : Bool),
    ((archH a).drop k.val ++ archH b).take 8 = ([e] ++ archH c).take 8 →
    k.val = 6 ∧ a = e := by
  decide +kernel

set_option maxRecDepth 4096 in
private lemma short_table (t : Antimorphism) : ∀ (k : Fin 13) (a : Bool),
    antiApply t ((archH a).drop k.val ++ [true]) = (archH a).drop k.val ++ [true] →
    a = act t true := by
  cases t <;> decide +kernel

private lemma inside_block (t : Antimorphism) (a : Bool) (s : List Bool) (k : Fin 13)
    (pal : antiApply (other t) ((archH a).drop k.val ++ applyMorphism archH s ++ [true]) =
      (archH a).drop k.val ++ applyMorphism archH s ++ [true]) :
    ∀ b ∈ a :: s, b = act (other t) true := by
  cases s with
  | nil =>
    simp only [show applyMorphism archH [] = [] by rfl, List.append_nil] at pal
    simp [short_table (other t) k a pal]
  | cons b s =>
    have eq := pal.symm
    rw [anti_cat, anti_bit, anti_cat, im_anti] at eq
    obtain ⟨c, v, ev⟩ : ∃ c v, antiApply t (b :: s) = c :: v := by
      have l := anti_len t (b :: s)
      cases h : antiApply t (b :: s) with
      | nil => simp [h] at l
      | cons c v => exact ⟨c, v, rfl⟩
    rw [ev] at eq
    have top := congrArg (List.take 8) eq
    change List.take 8 ((archH a).drop k.val ++ (archH b ++ applyMorphism archH s) ++ [true]) =
      List.take 8 ([act (other t) true] ++ ((archH c ++ applyMorphism archH v) ++ _)) at top
    rw [← List.append_assoc, List.append_assoc ((archH a).drop k.val ++ archH b),
      List.take_append_of_le_length (by rw [List.length_append, arch_len]; omega),
      List.append_assoc (archH c), ← List.append_assoc [act (other t) true],
      List.take_append_of_le_length (l₁ := [act (other t) true] ++ archH c)
        (by rw [List.length_append, arch_len]; omega)] at top
    obtain ⟨hk, ha⟩ := offset_table k a b c _ top
    have mid := pal
    rw [hk, show (archH a).drop 6 = [a] ++ phi 2 (!a) by cases a <;> rfl,
      List.append_assoc [a], reflected] at mid
    have e := mid.2.symm
    rw [anti_cat, im_anti] at e
    have uniform := half_shift a (b :: s) _ _ (anti_len t _) e
    intro d hd
    rcases List.mem_cons.mp hd with h | h
    · exact h.trans ha
    · exact (uniform d h).trans ha

private lemma overlap_pal (t : Antimorphism) (x z : List Bool) (h : z.length ≤ x.length)
    (e : antiApply t (x ++ z) = x ++ z) :
    antiApply t (x.drop z.length) = x.drop z.length := by
  let u := x.take z.length
  let v := x.drop z.length
  have hu : u.length = z.length := by simp [u, Nat.min_eq_left h]
  have ex : u ++ v = x := List.take_append_drop _ _
  have q : antiApply t (u ++ v ++ z) = u ++ v ++ z := by rw [ex]; exact e
  rw [anti_cat, anti_cat, List.append_assoc u] at q
  have q' := List.append_inj_right q ((anti_len t z).trans hu.symm)
  exact List.append_inj_left' q' ((anti_len t u).trans hu)

private lemma drop_head (x : List Bool) (j : ℕ) (h : j < x.length) :
    ∃ a s, x.drop j = a :: s := by
  cases hx : x.drop j with
  | nil =>
    have e := congrArg List.length hx
    rw [List.length_drop, List.length_nil] at e
    omega
  | cons a s => exact ⟨a, s, rfl⟩

private lemma image_drop (x : List Bool) (j k : ℕ) (h : j < x.length) (hk : k < 14)
    (a : Bool) (s : List Bool) (hs : x.drop j = a :: s) :
    (applyMorphism archH x ++ [true]).drop (14 * j + k) =
      (archH a).drop k ++ applyMorphism archH s ++ [true] := by
  have split : applyMorphism archH x =
      applyMorphism archH (x.take j) ++ (archH a ++ applyMorphism archH s) := by
    have e : x.take j ++ (a :: s) = x := by rw [← hs, List.take_append_drop]
    exact (congrArg (applyMorphism archH) e.symm).trans (applyMorphism_append archH _ _)
  have len : (applyMorphism archH (x.take j)).length = 14 * j := by
    rw [im_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)]
  rw [split, List.append_assoc (applyMorphism archH (x.take j)), ← List.drop_drop,
    List.drop_left' len,
    List.drop_append_of_le_length (by rw [List.length_append, arch_len]; omega),
    List.drop_append_of_le_length (by rw [arch_len]; omega)]

private lemma aligned (t : Antimorphism) (a : Bool) (s : List Bool)
    (pal : antiApply (other t) ((archH a).drop 13 ++ applyMorphism archH s ++ [true]) =
      (archH a).drop 13 ++ applyMorphism archH s ++ [true]) :
    antiApply t ([a] ++ s ++ [true]) = [a] ++ s ++ [true] := by
  rw [show (archH a).drop 13 = [!a] by cases a <;> rfl, reflected, im_anti] at pal
  rw [reflected]
  exact ⟨by
    have h := pal.1
    cases a <;> cases t <;> first | rfl | contradiction, im_inj pal.2⟩

private lemma reflected_extension (t : Antimorphism) (x y : List Bool)
    (j : ℕ) (hj : j ≤ x.length) (hs : antiApply t (x.drop j) = x.drop j)
    (minimal : ∀ q, List.IsPrefix x q → antiApply t q = q → y.length ≤ q.length) :
    y.length ≤ x.length + j := by
  have h := minimal (x ++ antiApply t (x.take j)) ⟨_, rfl⟩ (by
    have eq : antiApply t x = x.drop j ++ antiApply t (x.take j) := by
      calc
        _ = antiApply t (x.take j ++ x.drop j) := by rw [List.take_append_drop]
        _ = _ := by rw [anti_cat, hs]
    rw [anti_cat, anti_twice, eq, ← List.append_assoc, List.take_append_drop])
  rwa [List.length_append, anti_len, List.length_take, Nat.min_eq_left hj] at h

private lemma arch_no_shorter (t : Antimorphism) (x z w : List Bool)
    (bound : (x ++ [true] ++ z).length ≤ 2 * x.length)
    (hc : IsClosure t (x ++ [true]) (x ++ [true] ++ z))
    (hw : antiApply (other t) (applyMorphism archH x ++ [true] ++ w) =
      applyMorphism archH x ++ [true] ++ w) :
    (applyMorphism archH (x ++ [true] ++ z)).length ≤
      (applyMorphism archH x ++ [true] ++ w).length := by
  simp only [im_len, List.length_append, List.length_cons, List.length_nil] at bound ⊢
  apply Nat.le_of_not_gt
  intro short
  have small : z.length < x.length := by omega
  have old := overlap_pal t (x ++ [true]) z (by simp; omega) hc.2.1
  obtain ⟨b, v, hb⟩ := drop_head x z.length small
  rw [List.drop_append_of_le_length (Nat.le_of_lt small), hb] at old
  have required := ((reflected t b v).mp old).1
  let j := w.length / 14
  let k := w.length % 14
  have jk : w.length = 14 * j + k := by unfold j k; omega
  have hk : k < 14 := Nat.mod_lt _ (by decide)
  have earlier : j ≤ z.length := by omega
  have hx : j < x.length := by omega
  obtain ⟨a, s, ha⟩ := drop_head x j hx
  have new := overlap_pal (other t) (applyMorphism archH x ++ [true]) w
    (by rw [List.length_append, im_len]; omega) hw
  rw [jk, image_drop x j k hx hk a s ha] at new
  by_cases last : k = 13
  · rw [last] at new
    have sy : antiApply t ((x ++ [true]).drop j) = (x ++ [true]).drop j := by
      rw [List.drop_append_of_le_length (Nat.le_of_lt hx), ha]
      exact aligned t a s new
    have hl := reflected_extension t (x ++ [true]) (x ++ [true] ++ z) j (by simp; omega) sy hc.2.2
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  · have mem : b ∈ a :: s := by
      rw [← ha]
      apply (List.drop_sublist_drop_left x earlier).subset
      rw [hb]
      simp
    have bad := inside_block t a s ⟨k, by omega⟩ new b mem
    have e := required.symm.trans bad
    cases t <;> contradiction

private lemma arch_transport_at (t : Antimorphism) (x y : List Bool) (h : ArchStepAt t x y) :
    ArchStepAt (other t) (applyMorphism archH x) (applyMorphism archH y) := by
  obtain ⟨hl, hc⟩ := h
  refine ⟨by rw [im_len, im_len]; omega, ?_⟩
  obtain ⟨z, hz⟩ := hc.1
  subst y
  refine ⟨?_, ?_, ?_⟩
  · rw [applyMorphism_append, applyMorphism_append, applyMorphism_singleton]
    obtain ⟨u, hu⟩ : List.IsPrefix [true] (archH true) := ⟨_, rfl⟩
    exact ⟨u ++ applyMorphism archH z, by
      rw [List.append_assoc, ← List.append_assoc [true], hu, List.append_assoc]⟩
  · rw [im_anti, hc.2.1]
  · rintro _ ⟨w, rfl⟩ hw
    exact arch_no_shorter t x z w hl hc hw

/-- C8: Bounded closure transport: if `y` is a `t`-palindromic closure of `x ++ [1]` with
`|y| ≤ 2 |x|`, then `applyMorphism archH y` is an `(other t)`-palindromic closure of
`applyMorphism archH x ++ [1]` with `|applyMorphism archH y| ≤ 2 |applyMorphism archH x|`. -/
theorem arch_transport (x y : List Bool) (h : ArchStep x y) :
    ArchStep (applyMorphism archH x) (applyMorphism archH y) := by
  obtain ⟨hl, t, hc⟩ := h
  obtain ⟨hl', hc'⟩ := arch_transport_at t x y ⟨hl, hc⟩
  exact ⟨hl', other t, hc'⟩

private lemma archTheta_add_four (i : ℕ) :
    archTheta (i + 5) = other (archTheta (i + 1)) := by
  have h1 : archTheta (i + 5) =
      match (i + 4) % 8 with
      | 0 => Antimorphism.R | 1 => Antimorphism.R | 2 => Antimorphism.E | 3 => Antimorphism.R
      | 4 => Antimorphism.E | 5 => Antimorphism.E | 6 => Antimorphism.R | _ => Antimorphism.E := rfl
  have h2 : archTheta (i + 1) =
      match i % 8 with
      | 0 => Antimorphism.R | 1 => Antimorphism.R | 2 => Antimorphism.E | 3 => Antimorphism.R
      | 4 => Antimorphism.E | 5 => Antimorphism.E | 6 => Antimorphism.R | _ => Antimorphism.E := rfl
  rw [h1, h2]
  have hmod : (i + 4) % 8 = (i % 8 + 4) % 8 := by omega
  rw [hmod]
  rcases (show i % 8 = 0 ∨ i % 8 = 1 ∨ i % 8 = 2 ∨ i % 8 = 3 ∨
      i % 8 = 4 ∨ i % 8 = 5 ∨ i % 8 = 6 ∨ i % 8 = 7 by omega) with
    h | h | h | h | h | h | h | h <;> rw [h] <;> rfl

/-- C9: For every `i`, the closure chain satisfies `|archChain (i + 1)| ≤ 2 |archChain i|` and
`archChain (i + 1)` is the `archTheta (i + 1)`-palindromic closure of `archChain i ++ [1]`. -/
theorem arch_chain_step (i : ℕ) :
    (archChain (i + 1)).length ≤ 2 * (archChain i).length ∧
      IsClosure (archTheta (i + 1)) (archChain i ++ [true]) (archChain (i + 1)) := by
  refine arch_induct_four
    (fun j => ArchStepAt (archTheta (j + 1)) (archChain j) (archChain (j + 1)))
    arch_four_at (fun j ih => ?_) i
  have hth : archTheta (j + 4 + 1) = other (archTheta (j + 1)) := archTheta_add_four j
  rw [hth]
  exact arch_transport_at (archTheta (j + 1)) (archChain j) (archChain (j + 1)) ih

/-- C10: The counterexample word `archWord` is generated by the explicit directive bi-sequence
`(archDelta, archTheta) = (0 1^ω, E (R R E R E E R E)^ω)`. -/
theorem arch_isGeneratedBy : IsGeneratedBy archDelta archTheta archWord := by
  refine ⟨fun n => Nat.casesOn n [] archChain, rfl, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact arch_start
    | succ i => exact (arch_chain_step i).2
  · intro n
    cases n with
    | zero => rfl
    | succ i => exact arch_chain_prefix i

/-- C11: The counterexample word `archWord` is a binary generalized pseudostandard word. -/
theorem arch_isGeneralizedPseudostandard : IsGeneralizedPseudostandard archWord := by
  exact ⟨archDelta, archTheta, arch_isGeneratedBy⟩

/-- C12: Refutation of Conjecture 9 of Dvořáková and Velká (`arXiv:1701.04472v1`, p. 6;
*Integers* 18 (2018), #A21, Conjecture 1): there exists an aperiodic binary generalized
pseudostandard word, not standard Sturmian, that is a fixed point of a primitive morphism
yet is not fixed by `φ_k` for any `k ≥ 1`. -/
theorem not_conjecture_9 :
    ¬ (∀ u : ℕ → Bool, IsGeneralizedPseudostandard u → Aperiodic u →
      ¬ IsStandardSturmian u →
      (∃ f : Bool → List Bool, IsPrimitive f ∧ IsFixedPoint f u) →
      ∃ k : ℕ, 1 ≤ k ∧ IsFixedPoint (phi k) u) := by
  intro claim
  exact arch_excludes_phi (claim archWord arch_isGeneralizedPseudostandard arch_aperiodic
    arch_not_sturmian ⟨archH, arch_primitive, arch_fixed⟩)

end Arxiv1701_04472

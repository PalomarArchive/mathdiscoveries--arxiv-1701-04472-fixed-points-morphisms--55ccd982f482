/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Sanity tests of the specification

Hypothesis-satisfiability witnesses for the compared theorems, and affirmative and negative tests
covering every definition in `Challenge.lean`. No test uses a theorem stated in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace Arxiv1701_04472.Sanity

open Arxiv1701_04472

/-! ### Elementary helpers -/

private lemma length_le_of_prefix {w q : List Bool} (h : List.IsPrefix w q) :
    w.length ≤ q.length := by
  obtain ⟨t, rfl⟩ := h
  rw [List.length_append]
  exact Nat.le_add_right _ _

private lemma closure_011_0110 :
    IsClosure Antimorphism.R [false, true, true] [false, true, true, false] := by
  refine ⟨⟨[false], rfl⟩, rfl, ?_⟩
  intro q hq hpal
  obtain ⟨t, rfl⟩ := hq
  cases t with
  | nil => exact absurd hpal (by decide)
  | cons a t =>
    rw [List.length_append]
    show 4 ≤ 3 + (t.length + 1)
    omega

private def squareIndicator (n : ℕ) : Bool :=
  decide (∃ k ≤ n, k * k = n)

private lemma squareIndicator_sq (m : ℕ) : squareIndicator (m * m) = true := by
  unfold squareIndicator
  rw [decide_eq_true_eq]
  exact ⟨m, Nat.le_mul_self m, rfl⟩

private lemma squareIndicator_aperiodic : Aperiodic squareIndicator := by
  rintro ⟨N, p, hp, hper⟩
  let m := max N p + 1
  have hmN : N ≤ m * m := le_trans (le_trans (le_max_left N p) (Nat.le_succ _)) (Nat.le_mul_self m)
  have hmp : p < m := Nat.lt_succ_of_le (le_max_right N p)
  have h1 : squareIndicator (m * m + p) = true := (hper (m * m) hmN).trans (squareIndicator_sq m)
  unfold squareIndicator at h1
  rw [decide_eq_true_eq] at h1
  obtain ⟨k, _, hk⟩ := h1
  have hkm : m < k := by
    by_contra hle
    have hle' : k ≤ m := Nat.le_of_not_lt hle
    have hkk : k * k ≤ m * m := Nat.mul_le_mul hle' hle'
    omega
  have hge : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hkm hkm
  have hexp : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  omega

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

private lemma pre_const_false (n : ℕ) : pre (fun _ => false) n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show pre (fun _ => false) n ++ [false] = List.replicate (n + 1) false
    rw [ih, List.replicate_succ']

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- The type binders of `im_anti` are inhabited. -/
theorem im_anti_nonvacuous :
    ∃ (_ : Antimorphism) (_ : List Bool), True :=
  ⟨Antimorphism.R, [], trivial⟩

/-- The hypothesis of `arch_transport` is satisfiable. -/
theorem arch_transport_nonvacuous :
    ∃ (x y : List Bool) (_ : ArchStep x y), True :=
  ⟨[false, true], [false, true, true, false], ⟨by decide, Antimorphism.R, closure_011_0110⟩, trivial⟩

/-! ### Definition tests (affirmative and negative for all 22 definitions) -/

theorem sanity_pos_pre : pre (fun _ => false) 2 = [false, false] := rfl

theorem sanity_neg_pre : pre (fun _ => false) 2 ≠ [true] := by decide

theorem sanity_pos_isPrefixOf : IsPrefixOf [false, false] (fun _ => false) := rfl

theorem sanity_neg_isPrefixOf : ¬ IsPrefixOf [true] (fun _ => false) := by
  intro h
  change [true] = [false] at h
  cases h

theorem sanity_pos_wordPow : wordPow [true, false] 2 = [true, false, true, false] := rfl

theorem sanity_neg_wordPow : wordPow [true, false] 2 ≠ [true] := by decide

theorem sanity_pos_eventuallyPeriodic : EventuallyPeriodic (fun _ => false) :=
  ⟨0, 1, Nat.one_pos, fun _ _ => rfl⟩

theorem sanity_neg_eventuallyPeriodic :
    ¬ EventuallyPeriodic (fun n => decide (∃ k ≤ n, k * k = n)) :=
  squareIndicator_aperiodic

theorem sanity_pos_aperiodic : Aperiodic (fun n => decide (∃ k ≤ n, k * k = n)) :=
  squareIndicator_aperiodic

theorem sanity_neg_aperiodic : ¬ Aperiodic (fun _ => false) :=
  fun h => h ⟨0, 1, Nat.one_pos, fun _ _ => rfl⟩

theorem sanity_pos_applyMorphism :
    applyMorphism (phi 1) [false] = [false, true, true, false] := rfl

theorem sanity_neg_applyMorphism : applyMorphism (phi 1) [false] ≠ [true] := by decide

theorem sanity_pos_isPrimitive : IsPrimitive (phi 1) :=
  ⟨1, Nat.one_pos, fun a b => by cases a <;> cases b <;> decide⟩

theorem sanity_neg_isPrimitive : ¬ IsPrimitive (fun _ => [false]) := by
  rintro ⟨n, hn, hall⟩
  have hiter : ∀ k : ℕ, 0 < k → (applyMorphism (fun _ => [false]))^[k] [false] = [false] := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    clear hn hall hk
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      rfl
  have hmem := hall false true
  rw [hiter n hn] at hmem
  exact absurd hmem (by decide)

theorem sanity_pos_isFixedPoint : IsFixedPoint (fun _ => [false]) (fun _ => false) := by
  have him : ∀ n : ℕ, applyMorphism (fun _ => [false]) (List.replicate n false) =
      List.replicate n false := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show [false] ++ applyMorphism (fun _ => [false]) (List.replicate n false) =
        false :: List.replicate n false
      rw [ih]; rfl
  refine ⟨fun n => ?_, fun m => ⟨m, ?_⟩⟩
  · show applyMorphism (fun _ => [false]) (pre (fun _ => false) n) =
      pre (fun _ => false) (applyMorphism (fun _ => [false]) (pre (fun _ => false) n)).length
    rw [pre_const_false, him, List.length_replicate, pre_const_false]
  · rw [pre_const_false, him, List.length_replicate]

theorem sanity_neg_isFixedPoint : ¬ IsFixedPoint (fun _ => [true]) (fun _ => false) := by
  rintro ⟨hpre, _⟩
  have h1 := hpre 1
  change [true] = [false] at h1
  cases h1

theorem sanity_pos_phi : phi 1 false = [false, true, true, false] := rfl

theorem sanity_neg_phi : phi 1 false ≠ [true] := by decide

theorem sanity_pos_antimorphism : ∃ t : Antimorphism, t = Antimorphism.E :=
  ⟨Antimorphism.E, rfl⟩

theorem sanity_neg_antimorphism : Antimorphism.E ≠ Antimorphism.R := by
  intro h
  cases h

theorem sanity_pos_antiApply : antiApply Antimorphism.E [false, true] = [false, true] := rfl

theorem sanity_neg_antiApply : antiApply Antimorphism.R [false, true] ≠ [false, true] := by decide

theorem sanity_pos_isClosure :
    IsClosure Antimorphism.R [false, true, true] [false, true, true, false] :=
  closure_011_0110

theorem sanity_neg_isClosure : ¬ IsClosure Antimorphism.R [false, true] [false, true] := by
  rintro ⟨_, hpal, _⟩
  exact absurd hpal (by decide)

theorem sanity_pos_isGeneratedBy :
    IsGeneratedBy (fun _ => false) (fun _ => Antimorphism.R) (fun _ => false) := by
  refine ⟨fun n => List.replicate n false, rfl, fun n => ?_, fun n => ?_⟩
  · show IsClosure Antimorphism.R (List.replicate n false ++ [false]) (List.replicate (n + 1) false)
    rw [← List.replicate_succ']
    exact ⟨⟨[], List.append_nil _⟩, by simp [antiApply], fun _ hq _ => length_le_of_prefix hq⟩
  · show List.replicate n false = pre (fun _ => false) (List.replicate n false).length
    rw [List.length_replicate, pre_const_false]

theorem sanity_neg_isGeneratedBy :
    ¬ IsGeneratedBy (fun _ => true) (fun _ => Antimorphism.R) (fun _ => false) := by
  rintro ⟨w, hw0, hcl, hpre⟩
  have h1 := hcl 0
  rw [hw0, List.nil_append] at h1
  have hlen : (w 1).length = 1 :=
    Nat.le_antisymm (h1.2.2 [true] ⟨[], rfl⟩ rfl) (length_le_of_prefix h1.1)
  have hw1 : w 1 = [true] := by
    obtain ⟨t, ht⟩ := h1.1
    cases t with
    | nil => simpa using ht.symm
    | cons a t =>
      have : (w 1).length = 1 + (t.length + 1) := by rw [← ht]; simp; omega
      omega
  have hp := hpre 1
  rw [hw1] at hp
  change [true] = [false] at hp
  cases hp

theorem sanity_pos_isGeneralizedPseudostandard :
    IsGeneralizedPseudostandard (fun _ => false) :=
  ⟨fun _ => false, fun _ => Antimorphism.R, sanity_pos_isGeneratedBy⟩

theorem sanity_neg_isGeneralizedPseudostandard :
    ¬ IsGeneralizedPseudostandard (fun n => decide (0 < n)) := by
  rintro ⟨Δ, Θ, w, hw0, hcl, hpre⟩
  have hlen_ge : ∀ n : ℕ, n ≤ (w n).length := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h := length_le_of_prefix (hcl n).1
      rw [List.length_append, List.length_singleton] at h
      omega
  have h3 : 3 ≤ (w 3).length := hlen_ge 3
  have hpal := (hcl 2).2.1
  have hp3 : w 3 = pre (fun n => decide (0 < n)) (w 3).length := hpre 3
  set L := (w 3).length
  have hL : 3 ≤ L := h3
  have hlen_pre : (pre (fun n => decide (0 < n)) L).length = L := pre_length _ L
  rw [hp3] at hpal
  cases ht : Θ 2 with
  | R =>
    rw [ht] at hpal
    have h0 := congrArg (fun l => l[0]?) hpal
    have hget0 : (pre (fun n => decide (0 < n)) L)[0]? = some false := by
      rw [List.getElem?_eq_getElem (by omega), pre_getElem]; rfl
    have hrev0 : (antiApply Antimorphism.R (pre (fun n => decide (0 < n)) L))[0]? = some true := by
      simp only [antiApply]
      rw [List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
        List.getElem_reverse, pre_getElem]
      simp only [hlen_pre]
      simp
      omega
    rw [hrev0, hget0] at h0
    exact absurd h0 (by decide)
  | E =>
    rw [ht] at hpal
    have h1 := congrArg (fun l => l[1]?) hpal
    have hget1 : (pre (fun n => decide (0 < n)) L)[1]? = some true := by
      rw [List.getElem?_eq_getElem (by omega), pre_getElem]; rfl
    have he1 : (antiApply Antimorphism.E (pre (fun n => decide (0 < n)) L))[1]? = some false := by
      simp only [antiApply]
      rw [List.getElem?_eq_getElem (by rw [List.length_reverse, List.length_map]; omega),
        List.getElem_reverse, List.getElem_map, pre_getElem]
      simp only [List.length_map, hlen_pre]
      have hpos : 0 < L - 1 - 1 := by omega
      simp [hpos]
    rw [he1, hget1] at h1
    exact absurd h1 (by decide)

private def minPalDropGo (v : List Bool) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | fuel + 1 =>
    if (v.drop k).reverse = v.drop k then k
    else minPalDropGo v (k + 1) fuel

private def minPalDrop (v : List Bool) : ℕ :=
  minPalDropGo v 0 v.length

private lemma minPalDropGo_le (v : List Bool) (fuel : ℕ) :
    ∀ k : ℕ, minPalDropGo v k fuel ≤ k + fuel := by
  induction fuel with
  | zero => intro k; exact Nat.le_refl k
  | succ fuel ih =>
    intro k
    simp only [minPalDropGo]
    split_ifs
    · omega
    · have h := ih (k + 1)
      omega

private lemma minPalDropGo_pal (v : List Bool) (fuel : ℕ) :
    ∀ k : ℕ, (v.drop (k + fuel)).reverse = v.drop (k + fuel) →
    (v.drop (minPalDropGo v k fuel)).reverse = v.drop (minPalDropGo v k fuel) := by
  induction fuel with
  | zero => intro k h; exact h
  | succ fuel ih =>
    intro k h
    simp only [minPalDropGo]
    split_ifs with hp
    · exact hp
    · apply ih (k + 1)
      have heq : k + 1 + fuel = k + (fuel + 1) := by omega
      rw [heq]
      exact h

private lemma minPalDrop_pal (v : List Bool) :
    (v.drop (minPalDrop v)).reverse = v.drop (minPalDrop v) := by
  apply minPalDropGo_pal v v.length 0
  have hnil : v.drop (0 + v.length) = [] := by
    cases h : v.drop (0 + v.length) with
    | nil => rfl
    | cons a t =>
      exfalso
      have hl := congrArg List.length h
      rw [List.length_drop, List.length_cons] at hl
      omega
  rw [hnil]
  rfl

private lemma minPalDropGo_min (v : List Bool) (fuel : ℕ) :
    ∀ k j : ℕ, k ≤ j → j ≤ k + fuel → (v.drop j).reverse = v.drop j →
    minPalDropGo v k fuel ≤ j := by
  induction fuel with
  | zero => intro k j hkj _ _; exact hkj
  | succ fuel ih =>
    intro k j hkj hjf hjp
    simp only [minPalDropGo]
    split_ifs with hp
    · exact hkj
    · have hne : j ≠ k := by
        intro hjk
        subst hjk
        exact hp hjp
      exact ih (k + 1) j (by omega) (by omega) hjp

private lemma minPalDrop_min (v : List Bool) (j : ℕ) (hj : j ≤ v.length)
    (hjp : (v.drop j).reverse = v.drop j) : minPalDrop v ≤ j :=
  minPalDropGo_min v v.length 0 j (Nat.zero_le j) (by omega) hjp

private def rClosure (v : List Bool) : List Bool :=
  v ++ (v.take (minPalDrop v)).reverse

private lemma rClosure_pal (v : List Bool) :
    antiApply Antimorphism.R (rClosure v) = rClosure v := by
  simp only [antiApply, rClosure]
  set k := minPalDrop v
  have hdrop : (v.drop k).reverse = v.drop k := minPalDrop_pal v
  calc (v ++ (v.take k).reverse).reverse
      = (v.take k).reverse.reverse ++ v.reverse := by rw [List.reverse_append]
    _ = v.take k ++ v.reverse := by rw [List.reverse_reverse]
    _ = v.take k ++ (v.take k ++ v.drop k).reverse := by rw [List.take_append_drop]
    _ = v.take k ++ ((v.drop k).reverse ++ (v.take k).reverse) := by rw [List.reverse_append]
    _ = v.take k ++ (v.drop k ++ (v.take k).reverse) := by rw [hdrop]
    _ = (v.take k ++ v.drop k) ++ (v.take k).reverse := by rw [← List.append_assoc]
    _ = v ++ (v.take k).reverse := by rw [List.take_append_drop]

private lemma rClosure_isClosure (v : List Bool) :
    IsClosure Antimorphism.R v (rClosure v) := by
  refine ⟨⟨(v.take (minPalDrop v)).reverse, rfl⟩, rClosure_pal v, ?_⟩
  intro q hq hpal
  obtain ⟨r, rfl⟩ := hq
  change (v ++ r).reverse = v ++ r at hpal
  have hk_le : minPalDrop v ≤ v.length := by
    have h := minPalDropGo_le v v.length 0
    simpa [minPalDrop] using h
  have hrc_len : (rClosure v).length = v.length + minPalDrop v := by
    simp only [rClosure, List.length_append, List.length_reverse, List.length_take]
    omega
  rw [hrc_len, List.length_append]
  by_cases hrv : v.length ≤ r.length
  · omega
  · have hj : r.length ≤ v.length := by omega
    set j := r.length
    have h1 : r.reverse ++ ((v.drop j).reverse ++ (v.take j).reverse) =
        v.take j ++ (v.drop j ++ r) := by
      calc r.reverse ++ ((v.drop j).reverse ++ (v.take j).reverse)
          = r.reverse ++ (v.take j ++ v.drop j).reverse := by rw [List.reverse_append]
        _ = r.reverse ++ v.reverse := by rw [List.take_append_drop]
        _ = (v ++ r).reverse := by rw [← List.reverse_append]
        _ = v ++ r := hpal
        _ = (v.take j ++ v.drop j) ++ r := by rw [List.take_append_drop]
        _ = v.take j ++ (v.drop j ++ r) := List.append_assoc _ _ _
    have hlen1 : r.reverse.length = (v.take j).length := by
      rw [List.length_reverse, List.length_take]
      omega
    have h2 : (v.drop j).reverse ++ (v.take j).reverse = v.drop j ++ r :=
      (List.append_inj h1 hlen1).2
    have hdrop_pal : (v.drop j).reverse = v.drop j :=
      (List.append_inj h2 (by rw [List.length_reverse])).1
    have hmin : minPalDrop v ≤ j := minPalDrop_min v j hj hdrop_pal
    omega

private def nextPair (p : ℕ × ℕ) : ℕ × ℕ :=
  match p.1 with
  | 0 => (p.2 + 1, 0)
  | x + 1 => (x, p.2 + 1)

private def decodePair : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 => nextPair (decodePair k)

private lemma decodePair_diag (s : ℕ) :
    ∀ y : ℕ, y ≤ s → ∃ k : ℕ, decodePair k = (s - y, y) := by
  induction s with
  | zero =>
    intro y hy
    have hy0 : y = 0 := by omega
    subst hy0
    exact ⟨0, rfl⟩
  | succ s ihs =>
    intro y hy
    induction y with
    | zero =>
      obtain ⟨k, hk⟩ := ihs s (Nat.le_refl s)
      rw [Nat.sub_self] at hk
      refine ⟨k + 1, ?_⟩
      simp only [decodePair, hk]
      rfl
    | succ y ihy =>
      obtain ⟨k, hk⟩ := ihy (by omega)
      refine ⟨k + 1, ?_⟩
      have hsub : s + 1 - y = (s - y) + 1 := by omega
      have hsub2 : s + 1 - (y + 1) = s - y := by omega
      rw [hsub] at hk
      simp only [decodePair, hk, hsub2]
      rfl

private lemma decodePair_surj (x y : ℕ) : ∃ k : ℕ, decodePair k = (x, y) := by
  obtain ⟨k, hk⟩ := decodePair_diag (x + y) y (by omega)
  have hsub : x + y - y = x := by omega
  rw [hsub] at hk
  exact ⟨k, hk⟩

private def decodeBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | len + 1, bits => decide (bits % 2 = 1) :: decodeBits len (bits / 2)

private lemma decodeBits_surj (l : List Bool) :
    ∃ bits : ℕ, decodeBits l.length bits = l := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons b t ih =>
    obtain ⟨bits, hbits⟩ := ih
    cases b with
    | false =>
      refine ⟨2 * bits, ?_⟩
      have hmod : (2 * bits) % 2 = 0 := by omega
      have hdiv : (2 * bits) / 2 = bits := by omega
      rw [List.length_cons]
      simp only [decodeBits, hmod, hdiv, hbits]
      rfl
    | true =>
      refine ⟨2 * bits + 1, ?_⟩
      have hmod : (2 * bits + 1) % 2 = 1 := by omega
      have hdiv : (2 * bits + 1) / 2 = bits := by omega
      rw [List.length_cons]
      simp only [decodeBits, hmod, hdiv, hbits]
      rfl

private def decodeList (n : ℕ) : List Bool :=
  let p := decodePair n
  decodeBits p.1 p.2

private lemma decodeList_surj (l : List Bool) : ∃ n : ℕ, decodeList n = l := by
  obtain ⟨bits, hbits⟩ := decodeBits_surj l
  obtain ⟨n, hn⟩ := decodePair_surj l.length bits
  refine ⟨n, ?_⟩
  dsimp only [decodeList]
  rw [hn]
  exact hbits

private def slice (u : ℕ → Bool) (start : ℕ) : ℕ → List Bool
  | 0 => []
  | k + 1 => slice u start k ++ [u (start + k)]

private lemma slice_length (u : ℕ → Bool) (start k : ℕ) :
    (slice u start k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [slice, ih]

private lemma slice_getElem (u : ℕ → Bool) (start : ℕ) :
    ∀ (k i : ℕ) (h : i < (slice u start k).length),
    (slice u start k)[i] = u (start + i) := by
  intro k
  induction k with
  | zero => intro i h; simp [slice] at h
  | succ k ih =>
    intro i h
    have hl : (slice u start k).length = k := slice_length u start k
    simp only [slice] at h ⊢
    rw [List.getElem_append]
    split_ifs with hi
    · exact ih i hi
    · have : i = k := by simp [hl] at h hi; omega
      subst this
      simp [hl]

private def evPer (a b : List Bool) (n : ℕ) : Bool :=
  if n < a.length then a[n]?.getD false
  else if b.length = 0 then false
  else b[(n - a.length) % b.length]?.getD false

private lemma per_add_mul {u : ℕ → Bool} {N p : ℕ}
    (hper : ∀ n, N ≤ n → u (n + p) = u n) (r : ℕ) :
    ∀ q : ℕ, u (N + r + q * p) = u (N + r) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : N + r + (q + 1) * p = (N + r + q * p) + p := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [heq, hper _ (by omega), ih]

private lemma evPer_eq {u : ℕ → Bool} {N p : ℕ} (hp : 0 < p)
    (hper : ∀ n, N ≤ n → u (n + p) = u n) :
    evPer (pre u N) (slice u N p) = u := by
  funext n
  have ha : (pre u N).length = N := pre_length u N
  have hb : (slice u N p).length = p := slice_length u N p
  unfold evPer
  split_ifs with hlt hzero
  · rw [List.getElem?_eq_getElem hlt]
    exact pre_getElem u N n hlt
  · omega
  · have hmod : (n - (pre u N).length) % (slice u N p).length < (slice u N p).length := by
      rw [hb]
      exact Nat.mod_lt _ hp
    rw [List.getElem?_eq_getElem hmod]
    change (slice u N p)[(n - (pre u N).length) % (slice u N p).length] = u n
    rw [slice_getElem]
    have hdiv := Nat.mod_add_div (n - N) p
    rw [Nat.mul_comm] at hdiv
    have hn : n = N + (n - N) % p + ((n - N) / p) * p := by omega
    have hstep := per_add_mul hper ((n - N) % p) ((n - N) / p)
    rw [← hn] at hstep
    rw [ha, hb]
    exact hstep.symm

private def enumEP (k : ℕ) : ℕ → Bool :=
  let p := decodePair k
  evPer (decodeList p.1) (decodeList p.2)

private lemma enumEP_surj (u : ℕ → Bool) (hep : EventuallyPeriodic u) :
    ∃ k : ℕ, enumEP k = u := by
  obtain ⟨N, p, hp, hper⟩ := hep
  obtain ⟨na, hna⟩ := decodeList_surj (pre u N)
  obtain ⟨nb, hnb⟩ := decodeList_surj (slice u N p)
  obtain ⟨k, hk⟩ := decodePair_surj na nb
  refine ⟨k, ?_⟩
  dsimp only [enumEP]
  rw [hk, hna, hnb]
  exact evPer_eq hp hper

private def sturmW : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let w := sturmW n
    rClosure (w ++ [!(enumEP n w.length)])

private def sturmDelta (n : ℕ) : Bool :=
  !(enumEP n (sturmW n).length)

private def sturmU (i : ℕ) : Bool :=
  (sturmW (i + 1))[i]?.getD false

private lemma getElem?_eq_of_prefix {v w : List Bool} (hpre : List.IsPrefix v w)
    {i : ℕ} (hi : i < v.length) : v[i]? = w[i]? := by
  obtain ⟨r, rfl⟩ := hpre
  have hi2 : i < (v ++ r).length := by rw [List.length_append]; omega
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2, List.getElem_append_left hi]

private lemma sturmW_prefix_step (n : ℕ) :
    List.IsPrefix (sturmW n) (sturmW (n + 1)) := by
  obtain ⟨r, hr⟩ := (rClosure_isClosure (sturmW n ++ [sturmDelta n])).1
  refine ⟨sturmDelta n :: r, ?_⟩
  rw [List.append_assoc] at hr
  exact hr

private lemma sturmW_prefix_mono {m n : ℕ} (hmn : m ≤ n) :
    List.IsPrefix (sturmW m) (sturmW n) := by
  induction hmn with
  | refl => exact ⟨[], List.append_nil _⟩
  | @step k _ ih =>
    obtain ⟨r1, hr1⟩ := ih
    obtain ⟨r2, hr2⟩ := sturmW_prefix_step k
    exact ⟨r1 ++ r2, by rw [← List.append_assoc, hr1, hr2]⟩

private lemma sturmW_length_ge (n : ℕ) : n ≤ (sturmW n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := length_le_of_prefix (rClosure_isClosure (sturmW n ++ [sturmDelta n])).1
    rw [List.length_append, List.length_singleton] at h
    change (sturmW n).length + 1 ≤ (sturmW (n + 1)).length at h
    omega

private lemma sturmW_isPrefixOf (n : ℕ) : IsPrefixOf (sturmW n) sturmU := by
  unfold IsPrefixOf
  apply List.ext_getElem
  · rw [pre_length]
  · intro i h1 h2
    rw [pre_getElem]
    unfold sturmU
    rcases Nat.le_total n (i + 1) with hle | hle
    · have hq := getElem?_eq_of_prefix (sturmW_prefix_mono hle) h1
      rw [← hq, List.getElem?_eq_getElem h1]
      rfl
    · have hi' : i < (sturmW (i + 1)).length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (sturmW_length_ge (i + 1))
      have hq := getElem?_eq_of_prefix (sturmW_prefix_mono hle) hi'
      rw [hq, List.getElem?_eq_getElem h1]
      rfl

private lemma sturmU_aperiodic : Aperiodic sturmU := by
  intro hep
  obtain ⟨k, hk⟩ := enumEP_surj sturmU hep
  let idx := (sturmW k).length
  have hpre_k1 : sturmW (k + 1) = pre sturmU (sturmW (k + 1)).length :=
    sturmW_isPrefixOf (k + 1)
  have hstep : List.IsPrefix (sturmW k ++ [sturmDelta k]) (sturmW (k + 1)) :=
    (rClosure_isClosure (sturmW k ++ [sturmDelta k])).1
  have hidx_lt : idx < (sturmW k ++ [sturmDelta k]).length := by
    rw [List.length_append, List.length_singleton]
    omega
  have hval1 : (sturmW (k + 1))[idx]? = some (sturmDelta k) := by
    rw [← getElem?_eq_of_prefix hstep hidx_lt, List.getElem?_eq_getElem hidx_lt]
    congr 1
    rw [List.getElem_append]
    split_ifs with hlt
    · exfalso; omega
    · simp [idx]
  have hidx_lt2 : idx < (sturmW (k + 1)).length :=
    Nat.lt_of_lt_of_le hidx_lt (length_le_of_prefix hstep)
  have hval2 : (sturmW (k + 1))[idx]? = some (sturmU idx) := by
    have hlen : idx < (pre sturmU (sturmW (k + 1)).length).length := by
      rw [pre_length]
      exact hidx_lt2
    rw [hpre_k1, List.getElem?_eq_getElem hlen, pre_getElem]
  have heq : sturmU idx = sturmDelta k := Option.some.inj (hval2.symm.trans hval1)
  have hcontra : enumEP k idx = !(enumEP k idx) := by
    calc enumEP k idx = sturmU idx := congrFun hk idx
      _ = sturmDelta k := heq
      _ = !(enumEP k idx) := rfl
  cases h : enumEP k idx <;> simp [h] at hcontra

theorem sanity_pos_isStandardSturmian : ∃ u : ℕ → Bool, IsStandardSturmian u :=
  ⟨sturmU, sturmU_aperiodic, sturmDelta, sturmW, rfl,
    fun n => rClosure_isClosure (sturmW n ++ [sturmDelta n]), sturmW_isPrefixOf⟩

theorem sanity_neg_isStandardSturmian : ¬ IsStandardSturmian (fun _ => false) :=
  fun h => h.1 ⟨0, 1, Nat.one_pos, fun _ _ => rfl⟩

theorem sanity_pos_other : other Antimorphism.R = Antimorphism.E := rfl

theorem sanity_neg_other : other Antimorphism.R ≠ Antimorphism.R := by
  intro h
  change Antimorphism.E = Antimorphism.R at h
  cases h

theorem sanity_pos_archH :
    archH false = [false, true, true, false, true, true, false, true, false, false, true, false,
      false, true] := rfl

theorem sanity_neg_archH : archH false ≠ archH true := by decide

theorem sanity_pos_archWord : archWord 0 = false := by simp [archWord]

theorem sanity_neg_archWord : archWord 1 ≠ false := by
  have h1 : archWord 1 = true := by
    unfold archWord
    rw [Nat.digits_of_lt 14 1 (by decide) (by decide)]
    rfl
  rw [h1]
  decide

theorem sanity_pos_archChain : archChain 0 = [false, true] := rfl

theorem sanity_neg_archChain : archChain 0 ≠ [] := by decide

theorem sanity_pos_archStep : ArchStep [false, true] [false, true, true, false] :=
  ⟨by decide, Antimorphism.R, closure_011_0110⟩

theorem sanity_neg_archStep : ¬ ArchStep [] [false] := by
  rintro ⟨hlen, _⟩
  exact absurd hlen (by decide)

theorem sanity_pos_archDelta : archDelta 0 = false := rfl

theorem sanity_neg_archDelta : archDelta 1 ≠ false := by decide

theorem sanity_pos_archTheta : archTheta 0 = Antimorphism.E := rfl

theorem sanity_neg_archTheta : archTheta 1 ≠ Antimorphism.E := by
  intro h
  change Antimorphism.R = Antimorphism.E at h
  cases h

end Arxiv1701_04472.Sanity

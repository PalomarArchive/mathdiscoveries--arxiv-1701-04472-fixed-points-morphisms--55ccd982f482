/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Iterate

/-!
# Conjecture 9 of arXiv:1701.04472v1

Core definitions for fixed points of primitive morphisms among aperiodic binary generalized
pseudostandard words, following L. Dvořáková and T. Velká (`arXiv:1701.04472v1`, Section 4,
Conjecture 9; *Integers* 18 (2018), #A21, Conjecture 1), together with the 14-uniform
counterexample morphism `archH = φ₂ ∘ μ`, its fixed point `archWord`, and its closure chain.

The letter `0` is `false` and the letter `1` is `true`. Finite words are `List Bool`; infinite
words are functions `ℕ → Bool`, indexed from `0`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace Arxiv1701_04472

/-! ### Words -/

/-- The prefix `u₀ u₁ ⋯ uₙ₋₁` of length `n` of an infinite word. -/
def pre (u : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => pre u n ++ [u n]

/-- The finite word `w` is a prefix of the infinite word `u`. -/
def IsPrefixOf (w : List Bool) (u : ℕ → Bool) : Prop :=
  w = pre u w.length

/-- The power `v ^ k` of a finite word. -/
def wordPow (v : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => v ++ wordPow v k

/-- `u = w v^ω` for finite words `w, v`: from some index on, `u` repeats with
a positive period. -/
def EventuallyPeriodic (u : ℕ → Bool) : Prop :=
  ∃ N p : ℕ, 0 < p ∧ ∀ n : ℕ, N ≤ n → u (n + p) = u n

/-- An infinite word is aperiodic if it is not eventually periodic. -/
def Aperiodic (u : ℕ → Bool) : Prop :=
  ¬ EventuallyPeriodic u

/-! ### Morphisms -/

/-- The morphism of the free monoid on `{0, 1}` with letter images `f`. -/
def applyMorphism (f : Bool → List Bool) : List Bool → List Bool
  | [] => []
  | a :: w => f a ++ applyMorphism f w

/-- A morphism is primitive if, for some `n ≥ 1`, the `n`-th iterated images
of both letters contain both letters. -/
def IsPrimitive (f : Bool → List Bool) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ a b : Bool, b ∈ (applyMorphism f)^[n] [a]

/-- `u = f(u₀) f(u₁) f(u₂) ⋯`: the images of the prefixes of `u` are prefixes
of `u`, and their lengths are unbounded, so that the concatenation is an
infinite word. -/
def IsFixedPoint (f : Bool → List Bool) (u : ℕ → Bool) : Prop :=
  (∀ n : ℕ, IsPrefixOf (applyMorphism f (pre u n)) u) ∧
    ∀ m : ℕ, ∃ n : ℕ, m ≤ (applyMorphism f (pre u n)).length

/-- The morphism `φ_k : 0 ↦ 0(110)^k, 1 ↦ 1(001)^k` of equation (1). -/
def phi (k : ℕ) : Bool → List Bool
  | false => false :: wordPow [true, true, false] k
  | true => true :: wordPow [false, false, true] k

/-! ### Generalized pseudostandard words -/

/-- The two involutory antimorphisms over `{0, 1}`: the exchange
antimorphism `E` and the reversal map `R`. -/
inductive Antimorphism
  | E
  | R

/-- The action of an involutory antimorphism on finite words. -/
def antiApply : Antimorphism → List Bool → List Bool
  | Antimorphism.E, w => (w.map (fun b => !b)).reverse
  | Antimorphism.R, w => w.reverse

/-- `p` is the `t`-palindromic closure of `w`: the shortest `t`-palindrome
having `w` as a prefix. -/
def IsClosure (t : Antimorphism) (w p : List Bool) : Prop :=
  List.IsPrefix w p ∧ antiApply t p = p ∧
    ∀ q : List Bool, List.IsPrefix w q → antiApply t q = q →
      p.length ≤ q.length

/-- `u = u(Δ, Θ)`: there are words `w₀ = ε` and
`wₙ₊₁ = (wₙ δₙ₊₁)^{ϑₙ₊₁}`, all of them prefixes of `u`. The paper's
`δₙ₊₁, ϑₙ₊₁` are `Δ n, Θ n` here. As `|wₙ| ≥ n`, they determine `u`. -/
def IsGeneratedBy (Δ : ℕ → Bool) (Θ : ℕ → Antimorphism) (u : ℕ → Bool) :
    Prop :=
  ∃ w : ℕ → List Bool, w 0 = [] ∧
    (∀ n : ℕ, IsClosure (Θ n) (w n ++ [Δ n]) (w (n + 1))) ∧
    ∀ n : ℕ, IsPrefixOf (w n) u

/-- `u` is a binary generalized pseudostandard word. -/
def IsGeneralizedPseudostandard (u : ℕ → Bool) : Prop :=
  ∃ (Δ : ℕ → Bool) (Θ : ℕ → Antimorphism), IsGeneratedBy Δ Θ u

/-- `u` is standard Sturmian: aperiodic and equal to `u(Δ, R^ω)` for
some `Δ`. -/
def IsStandardSturmian (u : ℕ → Bool) : Prop :=
  Aperiodic u ∧ ∃ Δ : ℕ → Bool, IsGeneratedBy Δ (fun _ => Antimorphism.R) u

/-! ### Counterexample witness -/

/-- The involution swapping the two antimorphisms `R` and `E`. -/
def other : Antimorphism → Antimorphism
  | Antimorphism.R => Antimorphism.E
  | Antimorphism.E => Antimorphism.R

/-- The 14-uniform counterexample morphism `H = φ₂ ∘ μ : 0 ↦ 01101101001001, 1 ↦ 10010010110110`. -/
def archH (b : Bool) : List Bool :=
  phi 2 b ++ phi 2 (!b)

/-- The fixed point `u = H^ω(0)` of `archH`, computed from the base-14 digits of `n`
(reading digits from most significant to least significant starting at `false`). -/
def archWord (n : ℕ) : Bool :=
  (Nat.digits 14 n).foldr (fun d b => (archH b)[d]?.getD false) false

/-- The closure prefix chain `w₁, w₂, …` satisfying `archChain (n + 4) = applyMorphism archH (archChain n)`. -/
def archChain : ℕ → List Bool
  | 0 => [false, true]
  | 1 => [false, true, true, false]
  | 2 => phi 2 false
  | 3 => archH false
  | n + 4 => applyMorphism archH (archChain n)

/-- Bounded closure step: `|y| ≤ 2 |x|` and `y` is a `t`-palindromic closure of `x ++ [1]`. -/
def ArchStep (x y : List Bool) : Prop :=
  y.length ≤ 2 * x.length ∧ ∃ t : Antimorphism, IsClosure t (x ++ [true]) y

/-- Directive letter sequence `Δ = 0 1^ω` for `archWord`. -/
def archDelta : ℕ → Bool
  | 0 => false
  | _ + 1 => true

/-- Directive antimorphism sequence `Θ = E (R R E R E E R E)^ω` for `archWord`. -/
def archTheta : ℕ → Antimorphism
  | 0 => Antimorphism.E
  | n + 1 =>
    match n % 8 with
    | 0 => Antimorphism.R
    | 1 => Antimorphism.R
    | 2 => Antimorphism.E
    | 3 => Antimorphism.R
    | 4 => Antimorphism.E
    | 5 => Antimorphism.E
    | 6 => Antimorphism.R
    | _ => Antimorphism.E

/-- C1: The counterexample morphism `archH` is primitive (attained at `n = 1`). -/
theorem arch_primitive : IsPrimitive archH := by
  sorry

/-- C2: The infinite word `archWord` is a fixed point of `archH`. -/
theorem arch_fixed : IsFixedPoint archH archWord := by
  sorry

/-- C3: For every `n`, `archWord (14 n) = archWord n` and `archWord (14 n + 7) = !(archWord n)`. -/
theorem arch_column (n : ℕ) :
    archWord (14 * n) = archWord n ∧ archWord (14 * n + 7) = !(archWord n) := by
  sorry

/-- C4: The counterexample word `archWord` is aperiodic (not eventually periodic). -/
theorem arch_aperiodic : Aperiodic archWord := by
  sorry

/-- C5: The counterexample word `archWord` is not standard Sturmian. -/
theorem arch_not_sturmian : ¬ IsStandardSturmian archWord := by
  sorry

/-- C6: For no integer `k ≥ 1` is `archWord` a fixed point of `φ_k`. -/
theorem arch_excludes_phi : ¬ ∃ k : ℕ, 1 ≤ k ∧ IsFixedPoint (phi k) archWord := by
  sorry

/-- C7: Intertwining symmetry: `archH` swaps `R` and `E` on every finite binary word `s`, i.e.,
`antiApply (other t) (applyMorphism archH s) = applyMorphism archH (antiApply t s)`. -/
theorem im_anti (t : Antimorphism) (s : List Bool) :
    antiApply (other t) (applyMorphism archH s) = applyMorphism archH (antiApply t s) := by
  sorry

/-- C8: Bounded closure transport: if `y` is a `t`-palindromic closure of `x ++ [1]` with
`|y| ≤ 2 |x|`, then `applyMorphism archH y` is an `(other t)`-palindromic closure of
`applyMorphism archH x ++ [1]` with `|applyMorphism archH y| ≤ 2 |applyMorphism archH x|`. -/
theorem arch_transport (x y : List Bool) (h : ArchStep x y) :
    ArchStep (applyMorphism archH x) (applyMorphism archH y) := by
  sorry

/-- C9: For every `i`, the closure chain satisfies `|archChain (i + 1)| ≤ 2 |archChain i|` and
`archChain (i + 1)` is the `archTheta (i + 1)`-palindromic closure of `archChain i ++ [1]`. -/
theorem arch_chain_step (i : ℕ) :
    (archChain (i + 1)).length ≤ 2 * (archChain i).length ∧
      IsClosure (archTheta (i + 1)) (archChain i ++ [true]) (archChain (i + 1)) := by
  sorry

/-- C10: The counterexample word `archWord` is generated by the explicit directive bi-sequence
`(archDelta, archTheta) = (0 1^ω, E (R R E R E E R E)^ω)`. -/
theorem arch_isGeneratedBy : IsGeneratedBy archDelta archTheta archWord := by
  sorry

/-- C11: The counterexample word `archWord` is a binary generalized pseudostandard word. -/
theorem arch_isGeneralizedPseudostandard : IsGeneralizedPseudostandard archWord := by
  sorry

/-- C12: Refutation of Conjecture 9 of Dvořáková and Velká (`arXiv:1701.04472v1`, p. 6;
*Integers* 18 (2018), #A21, Conjecture 1): there exists an aperiodic binary generalized
pseudostandard word, not standard Sturmian, that is a fixed point of a primitive morphism
yet is not fixed by `φ_k` for any `k ≥ 1`. -/
theorem not_conjecture_9 :
    ¬ (∀ u : ℕ → Bool, IsGeneralizedPseudostandard u → Aperiodic u →
      ¬ IsStandardSturmian u →
      (∃ f : Bool → List Bool, IsPrimitive f ∧ IsFixedPoint f u) →
      ∃ k : ℕ, 1 ≤ k ∧ IsFixedPoint (phi k) u) := by
  sorry

end Arxiv1701_04472

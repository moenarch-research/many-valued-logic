/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ManyValuedLogic.Kleene
public import Mathlib.Data.Sum.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Zorn

/-!
# Least fixed points and the truth predicate

S. Kripke, *Outline of a Theory of Truth* (1975), interprets the word "true" in a language that
contains it. Because the strong Kleene connectives are monotone in the order of information, the
step from an interpretation of "true" to the resulting truth values of the sentences is monotone,
and so it has fixed points, among them a least one.

The language here is propositional. A family of named sentences is given, and formulas can say of a
named sentence that it is true. This is enough for the liar, for the truth teller and for chains
of reference. Quantification over sentences is not covered.

## Main results

* `exists_isLeast_fixedPoint`: a monotone map on a partial order in which every chain has a
  supremum has a least fixed point. The empty chain is included, so there is a least element.
* `SentenceSystem.exists_isLeast_fixedPoint_jump`: there is a least interpretation of "true" under
  which each sentence has the same truth value as the claim that it is true.
* `SentenceSystem.eq_u_of_liar`: a sentence that says of itself that it is not true is undefined in
  every fixed point.
* `SentenceSystem.leastFixedPoint_truthTeller`: a sentence that says of itself that it is true is
  undefined in the least fixed point. By `SentenceSystem.mem_fixedPoints_truthTeller` other fixed
  points can give it any value.
-/

@[expose] public section

namespace ManyValuedLogic

open Three

universe u v

/-- A monotone map on a partial order with a least element, in which every chain has a least upper
bound, has a least fixed point. It is even the least of all `y` with `g y ≤ y`. -/
theorem exists_isLeast_fixedPoint {α : Type u} [PartialOrder α]
    (sup : ∀ c : Set α, IsChain (· ≤ ·) c → ∃ s, IsLUB c s) {g : α → α} (hg : Monotone g) :
    ∃ x, g x = x ∧ ∀ y, g y ≤ y → x ≤ y := by
  obtain ⟨m, hm⟩ := zorn_le₀ {x | x ≤ g x ∧ ∀ y, g y ≤ y → x ≤ y} fun c hc hchain => by
    obtain ⟨s, hs⟩ := sup c hchain
    exact ⟨s, ⟨hs.2 fun x hx => (hc hx).1.trans (hg (hs.1 hx)),
      fun y hy => hs.2 fun x hx => (hc hx).2 y hy⟩, hs.1⟩
  have hgm : g m ∈ {x | x ≤ g x ∧ ∀ y, g y ≤ y → x ≤ y} :=
    ⟨hg hm.prop.1, fun y hy => (hg (hm.prop.2 y hy)).trans hy⟩
  exact ⟨m, (hm.le_of_ge hgm hm.prop.1).antisymm hm.prop.1, hm.prop.2⟩

/-- Every chain of three-valued interpretations has a least upper bound: take the information that
any member of the chain provides. -/
theorem exists_isLUB_of_isChain {ι : Type u} {c : Set (ι → Three)} (hc : IsChain (· ≤ ·) c) :
    ∃ s, IsLUB c s := by
  classical
  have agree : ∀ v ∈ c, ∀ w ∈ c, ∀ i, v i ≠ u → w i ≠ u → v i = w i := by
    intro v hv w hw i h₁ h₂
    rcases hc.total hv hw with h | h
    · exact (h i).resolve_left h₁
    · exact ((h i).resolve_left h₂).symm
  let s : ι → Three := fun i => if h : ∃ v ∈ c, v i ≠ u then h.choose i else u
  have hs : ∀ v ∈ c, ∀ i, v i ≠ u → s i = v i := by
    intro v hv i hi
    have h : ∃ v ∈ c, v i ≠ u := ⟨v, hv, hi⟩
    simp only [s, dite_eq_left h]
    exact agree _ h.choose_spec.1 v hv i h.choose_spec.2 hi
  refine ⟨s, fun v hv i => ?_, fun w hw i => ?_⟩
  · by_cases hi : v i = u
    · exact .inl hi
    · exact .inr (hs v hv i hi).symm
  · by_cases h : ∃ v ∈ c, v i ≠ u
    · obtain ⟨v, hv, hi⟩ := h
      rw [hs v hv i hi]
      exact hw hv i
    · exact .inl (dite_eq_right h)

/-- A family of named sentences that can speak about each other's truth. An atom `Sum.inl b` of a
sentence is an ordinary atom, and an atom `Sum.inr s` says that the sentence named `s` is true. -/
structure SentenceSystem (Base : Type u) (Name : Type v) where
  /-- The sentence with the given name. -/
  sentence : Name → Formula (Base ⊕ Name)

namespace SentenceSystem

variable {Base : Type u} {Name : Type v} (S : SentenceSystem Base Name) (w : Base → Three)

/-- Kripke's jump. Given values of the ordinary atoms and an interpretation of "true", it returns
the values of the named sentences. -/
def jump (v : Name → Three) : Name → Three :=
  fun s => strongKleene.eval (Sum.elim w v) (S.sentence s)

/-- The jump is monotone in the order of information. -/
theorem monotone_jump : Monotone (S.jump w) := fun _ _ h s =>
  monotone_eval_strongKleene (S.sentence s) (Sum.rec (fun _ => le_rfl) h)

/-- There is a least interpretation of "true" that agrees with the values of the sentences. -/
theorem exists_isLeast_fixedPoint_jump : ∃ v, IsLeast (Function.fixedPoints (S.jump w)) v :=
  have ⟨v, hv, hle⟩ :=
    exists_isLeast_fixedPoint (fun _ => exists_isLUB_of_isChain) (S.monotone_jump w)
  ⟨v, hv, fun _ hy => hle _ hy.le⟩

/-- The least fixed point of the jump. -/
noncomputable def leastFixedPoint : Name → Three := (S.exists_isLeast_fixedPoint_jump w).choose

/-- `leastFixedPoint` is a fixed point of the jump, and it lies below every other one. -/
theorem isLeast_leastFixedPoint :
    IsLeast (Function.fixedPoints (S.jump w)) (S.leastFixedPoint w) :=
  (S.exists_isLeast_fixedPoint_jump w).choose_spec

/-- In a fixed point a sentence has the same value as the claim that it is true. -/
theorem eval_sentence_eq {v : Name → Three} (hv : v ∈ Function.fixedPoints (S.jump w))
    (s : Name) : strongKleene.eval (Sum.elim w v) (S.sentence s) =
      strongKleene.eval (Sum.elim w v) (.atom (.inr s)) :=
  congrFun hv s

/-- The liar, a sentence that says of itself that it is not true, is undefined in every fixed
point. -/
theorem eq_u_of_liar {s : Name} (hs : S.sentence s = ∼(.atom (.inr s))) {v : Name → Three}
    (hv : v ∈ Function.fixedPoints (S.jump w)) : v s = u := by
  have h : neg (v s) = v s := by
    simpa [hs, LogicalMatrix.eval, strongKleene] using S.eval_sentence_eq w hv s
  revert h
  generalize v s = x
  revert x; decide

/-- The truth teller, a sentence that says of itself that it is true, is undefined in the least
fixed point. -/
theorem leastFixedPoint_truthTeller {s : Name} (hs : S.sentence s = .atom (.inr s)) :
    S.leastFixedPoint w s = u := by
  classical
  -- Withdraw the value of `s` from the least fixed point; the result is still closed under the
  -- jump.
  obtain ⟨x, hx, hle⟩ :=
    exists_isLeast_fixedPoint (fun _ => exists_isLUB_of_isChain) (S.monotone_jump w)
  have hmin := (S.isLeast_leastFixedPoint w).2 hx
  let y : Name → Three := fun r => if r = s then u else x r
  have hyx : y ≤ x := fun r => by
    by_cases h : r = s
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  have hy : S.jump w y ≤ y := fun r => by
    by_cases h : r = s
    · subst h; exact .inr (by simp [jump, hs, LogicalMatrix.eval])
    · have := S.monotone_jump w hyx r
      rw [hx] at this
      simpa [y, h] using this
  have h₁ := hle y hy s
  simp only [y, ite_true, le_def, or_self] at h₁
  have h₂ := hmin s
  rw [h₁] at h₂
  exact h₂.elim id id

/-- For a truth teller on its own each of the three values gives a fixed point. -/
theorem mem_fixedPoints_truthTeller (x : Three) : (fun _ => x) ∈
    Function.fixedPoints ((⟨fun s => .atom (.inr s)⟩ : SentenceSystem Base Unit).jump w) :=
  rfl

end SentenceSystem

end ManyValuedLogic

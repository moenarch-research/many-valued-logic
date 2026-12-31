/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ManyValuedLogic

/-! Positive and negative instances of the central definitions, and non-vacuity of the theorems. -/

namespace ManyValuedLogicTest

open ManyValuedLogic LogicalMatrix Three

/-! ### Consequence relations -/

/-- The least consequence relation: only premises follow. -/
def leastConsequence (Form : Type) : ConsequenceRelation Form where
  Entails Γ φ := φ ∈ Γ
  refl h := h
  cut h hφ := h _ hφ

example : (leastConsequence ℕ).Finitary := fun _ φ h =>
  ⟨{φ}, Set.singleton_subset_iff.mpr h, Set.finite_singleton φ, rfl⟩

/-- Not every relation is a consequence relation: "`φ` is not a premise" is not reflexive. -/
example : ¬ ∃ C : ConsequenceRelation ℕ, ∀ Γ φ, C.Entails Γ φ ↔ φ ∉ Γ := fun ⟨C, h⟩ =>
  (h {0} 0).mp (C.refl rfl) rfl

/-- A consequence relation that is not finitary: everything follows from infinitely many premises,
and otherwise only the premises follow. -/
def infinitary : ConsequenceRelation ℕ where
  Entails Γ φ := φ ∈ Γ ∨ Γ.Infinite
  refl := .inl
  cut {Γ Δ φ} h hφ := by
    by_cases hΓ : Γ.Infinite
    · exact .inr hΓ
    · have hsub : Δ ⊆ Γ := fun ψ hψ => (h ψ hψ).resolve_right hΓ
      exact hφ.imp (@hsub φ) (·.mono hsub)

example : ¬ infinitary.Finitary := fun h => by
  obtain ⟨Γ₀, hsub, hfin, h₀ | h₀⟩ := @h {0}ᶜ 0 (.inr (Set.finite_singleton 0).infinite_compl)
  · exact hsub h₀ rfl
  · exact h₀ hfin

/-- The consequence operator of a matrix is a closure operator on sets of formulas. -/
example : ConsequenceRelation.equivClosureOperator.symm
    (strongKleene.consequence ℕ).closure = strongKleene.consequence ℕ :=
  ConsequenceRelation.equivClosureOperator.symm_apply_apply _

/-- Compactness is not vacuous: this premise set is infinite, and one premise is enough. -/
example : (strongKleene.consequence ℕ).Entails (Set.range .atom) (.atom 3 ⋎ .atom 4) :=
  (strongKleene.consequence ℕ).mono (Set.singleton_subset_iff.mpr ⟨3, rfl⟩)
    (strongKleene_disj_intro _ _)

/-- Structurality is a real restriction: "one particular atom always follows" is a consequence
relation that is not closed under substitution. -/
example : let C : ConsequenceRelation (Formula Bool) :=
      { Entails := fun Γ φ => φ ∈ Γ ∨ φ = .atom true
        refl := .inl
        cut := fun h hφ => hφ.elim (h _) .inr }
    C.Entails ∅ (.atom true) ∧
      ¬ C.Entails (Formula.subst (fun _ : Bool => .atom false) '' ∅)
        ((Formula.atom true).subst fun _ => .atom false) := by
  simp [Formula.subst]

/-! ### Values and orders -/

/-- The order of information is not the order of truth. -/
example : u ≤ f ∧ u ≤ t ∧ ¬ f ≤ u ∧ ¬ f ≤ t ∧ ¬ t ≤ f := by decide

/-- With `f < u < t` as order of truth, the strong tables are minimum and maximum. -/
example : ∀ x y : Three,
    lukasiewiczThreeHom.toFun (strongConj x y) =
        min (lukasiewiczThreeHom.toFun x) (lukasiewiczThreeHom.toFun y) ∧
      lukasiewiczThreeHom.toFun (strongDisj x y) =
        max (lukasiewiczThreeHom.toFun x) (lukasiewiczThreeHom.toFun y) := by decide

/-- Kleene's characterisation of the strong tables: a compound of undefined parts has a classical
value iff all classical ways to fill the gaps give this value. -/
example : ∀ x y : Three, ∀ b : Bool,
    (strongConj x y = ofBool b ↔ ∀ b₁ b₂, x ≤ ofBool b₁ → y ≤ ofBool b₂ → (b₁ && b₂) = b) ∧
    (strongDisj x y = ofBool b ↔ ∀ b₁ b₂, x ≤ ofBool b₁ → y ≤ ofBool b₂ → (b₁ || b₂) = b) ∧
    (strongImp x y = ofBool b ↔ ∀ b₁ b₂, x ≤ ofBool b₁ → y ≤ ofBool b₂ → (!b₁ || b₂) = b) := by
  decide

/-- The weak tables: a compound is undefined iff a part is, and classical otherwise. -/
example : ∀ x y : Three,
    (weakConj x y = u ↔ x = u ∨ y = u) ∧ (weakDisj x y = u ↔ x = u ∨ y = u) ∧
    (weakImp x y = u ↔ x = u ∨ y = u) ∧ (x ≠ u → y ≠ u → weakConj x y = strongConj x y ∧
      weakDisj x y = strongDisj x y ∧ weakImp x y = strongImp x y) := by decide

/-- With five values `x ⇒ y` is 1 if `x ≤ y`, and otherwise falls short of 1 by the difference. -/
example : ∀ x y : Fin 5, ((lukasiewicz 4).neg x : ℕ) = 4 - x ∧
    ((lukasiewicz 4).imp x y : ℕ) = if x ≤ y then 4 else 4 - (x - y) := by decide

/-- The number 3 of `lukasiewicz 4` stands for the degree 3/4. -/
example : ((lukasiewiczRatHom (n := 4) (by decide)).toFun 3 : ℚ) = 3 / 4 := by
  simp [lukasiewiczRatHom]

/-- One truth value makes everything a tautology. This is why the theorems ask for `0 < n`. -/
example (φ : Formula ℕ) : (lukasiewicz 0).Tautology φ :=
  fun _ => Subsingleton.elim (α := Fin 1) _ _

/-! ### The logics are consistent and not trivial -/

example : ¬ strongKleene.Entails {.atom true} (.atom false) := fun h =>
  absurd (h (fun b => if b then t else f) (by rintro _ rfl; rfl))
    (show (f : Three) ≠ t by decide)

/-- Excluded middle for atoms can be satisfied in strong Kleene logic, so classical recovery is not
vacuous. -/
example : ∃ v : ℕ → Three, ∀ ψ ∈ Set.range fun a : ℕ => (.atom a ⋎ ∼(.atom a) : Formula ℕ),
    strongKleene.eval v ψ ∈ strongKleene.designated :=
  ⟨fun _ => t, by rintro _ ⟨a, rfl⟩; rfl⟩

/-- Recovery at work: excluded middle for a compound follows from excluded middle for its atoms. -/
example : strongKleene.Entails (∅ ∪ Set.range fun a : Bool => .atom a ⋎ ∼(.atom a))
    ((.atom true ⇒ .atom false) ⋎ ∼(.atom true ⇒ .atom false)) :=
  classical_entails_iff_strongKleene.mp ((classical.entails_empty_iff).mpr (by decide))

/-- Monotonicity in the order of information matters for the fixed points. A sentence that says "if
I am true, then I am not true" has no value at all in Ł₃. In strong Kleene logic it is undefined. -/
example : (∀ x, lukasiewiczImp x (neg x) ≠ x) ∧ strongImp u (neg u) = u := by decide

/-- Gödel's theorem is not vacuous: there are matrices that validate intuitionistic logic, and
infinite Heyting algebras are among them. -/
example (φ : Formula ℕ) (h : Intuitionistic ∅ φ) : (heyting (Set ℕ)).Tautology φ :=
  h.tautology_heyting _

/-- The Gödel operations are those of the Heyting algebra on a chain. -/
example : godelChain (Fin 4) =
    @heyting (Fin 4) (LinearOrder.toBiheytingAlgebra (Fin 4)).toHeytingAlgebra := rfl

end ManyValuedLogicTest

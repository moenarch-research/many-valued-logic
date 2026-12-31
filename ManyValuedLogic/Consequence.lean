/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Closure

/-!
# Consequence relations

A consequence relation in the sense of Tarski relates sets of formulas to formulas. The formulas
can be of any type here. The only thing that matters is what follows from what.

The notion goes back to A. Tarski, *Fundamentale Begriffe der Methodologie der deduktiven
Wissenschaften I* (1930). Tarski works with the operator that sends a set of premises to the set of
its consequences and includes finitarity among his axioms. Here finitarity is a separate property,
as is now usual.

## Main definitions

* `ManyValuedLogic.ConsequenceRelation`: reflexive relations closed under cut.
* `ManyValuedLogic.ConsequenceRelation.Finitary`: whatever follows, follows from finitely many
  premises.
* `ManyValuedLogic.ConsequenceRelation.equivClosureOperator`: consequence relations are the same
  thing as closure operators on sets of formulas.
-/

@[expose] public section

namespace ManyValuedLogic

universe u

/-- A Tarskian consequence relation on a type of formulas. Monotonicity follows from the two
fields, see `ConsequenceRelation.mono`. -/
@[ext]
structure ConsequenceRelation (Form : Type u) where
  /-- `Entails Γ φ`: the formula `φ` follows from the set `Γ`. -/
  Entails : Set Form → Form → Prop
  /-- Each premise follows. -/
  refl : ∀ {Γ : Set Form} {φ : Form}, φ ∈ Γ → Entails Γ φ
  /-- What follows from consequences of `Γ` follows from `Γ`. -/
  cut : ∀ {Γ Δ : Set Form} {φ : Form}, (∀ ψ ∈ Δ, Entails Γ ψ) → Entails Δ φ → Entails Γ φ

namespace ConsequenceRelation

variable {Form : Type u} (C : ConsequenceRelation Form) {Γ Δ : Set Form} {φ : Form}

/-- More premises have more consequences. -/
theorem mono (h : Γ ⊆ Δ) (hφ : C.Entails Γ φ) : C.Entails Δ φ :=
  C.cut (fun _ hψ => C.refl (h hψ)) hφ

/-- Whatever follows from `Γ`, follows from a finite part of `Γ`. -/
def Finitary : Prop :=
  ∀ ⦃Γ : Set Form⦄ ⦃φ : Form⦄, C.Entails Γ φ → ∃ Γ₀ ⊆ Γ, Γ₀.Finite ∧ C.Entails Γ₀ φ

/-- The operator that sends a set of premises to the set of its consequences. -/
def closure : ClosureOperator (Set Form) :=
  .mk' (fun Γ => {φ | C.Entails Γ φ}) (fun _ _ h _ hφ => C.mono h hφ) (fun _ _ => C.refl)
    fun _ _ hφ => C.cut (fun _ hψ => hψ) hφ

/-- The closure of `Γ` consists of the formulas that follow from `Γ`. -/
@[simp]
theorem mem_closure : φ ∈ C.closure Γ ↔ C.Entails Γ φ := Iff.rfl

/-- Every closure operator on sets of formulas is the consequence operator of a consequence
relation. -/
def ofClosureOperator (c : ClosureOperator (Set Form)) : ConsequenceRelation Form where
  Entails Γ φ := φ ∈ c Γ
  refl h := c.le_closure _ h
  cut h hφ := c.closure_min h (c.isClosed_closure _) hφ

/-- Consequence relations and closure operators on sets of formulas are the same thing. -/
def equivClosureOperator : ConsequenceRelation Form ≃ ClosureOperator (Set Form) where
  toFun := closure
  invFun := ofClosureOperator
  left_inv _ := rfl
  right_inv _ := ClosureOperator.ext _ _ fun _ => rfl

end ConsequenceRelation

end ManyValuedLogic

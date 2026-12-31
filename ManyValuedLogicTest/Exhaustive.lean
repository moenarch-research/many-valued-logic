/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ManyValuedLogic

/-! Truth tables as a decision procedure: a table of laws against logics, evaluated by `decide`.
Every statement below runs through all valuations of the atoms involved. -/

namespace ManyValuedLogicTest

open ManyValuedLogic LogicalMatrix

/-- Two atoms, for most of the table. -/
abbrev p : Formula (Fin 2) := .atom 0
abbrev q : Formula (Fin 2) := .atom 1

/-- Three atoms, for a few laws that need them. -/
abbrev P : Formula (Fin 3) := .atom 0
abbrev Q : Formula (Fin 3) := .atom 1
abbrev R : Formula (Fin 3) := .atom 2

/-- One row of the table: in which logics an entailment is valid. -/
structure Verdict where
  /-- strong Kleene -/
  k3 : Bool
  /-- weak Kleene -/
  wk : Bool
  /-- Łukasiewicz with three values -/
  l3 : Bool
  /-- the Gödel chain with three elements -/
  g3 : Bool
  /-- classical logic -/
  cl : Bool
  deriving DecidableEq

/-- Compute the row of an entailment. -/
def verdict (Γ : Finset (Formula (Fin 2))) (φ : Formula (Fin 2)) : Verdict :=
  ⟨decide (strongKleene.Entails ↑Γ φ), decide (weakKleene.Entails ↑Γ φ),
    decide (lukasiewiczThree.Entails ↑Γ φ), decide ((godelChain (Fin 3)).Entails ↑Γ φ),
    decide (classical.Entails ↑Γ φ)⟩

/-! Tautologies. The columns are K₃, weak Kleene, Ł₃, G₃ and classical logic. -/

-- identity
example : verdict ∅ (p ⇒ p) = ⟨false, false, true, true, true⟩ := by decide
-- excluded middle
example : verdict ∅ (p ⋎ ∼p) = ⟨false, false, false, false, true⟩ := by decide
-- weak excluded middle
example : verdict ∅ (∼p ⋎ ∼∼p) = ⟨false, false, false, true, true⟩ := by decide
-- non-contradiction
example : verdict ∅ (∼(p ⋏ ∼p)) = ⟨false, false, false, true, true⟩ := by decide
-- double negation elimination
example : verdict ∅ (∼∼p ⇒ p) = ⟨false, false, true, false, true⟩ := by decide
-- double negation introduction
example : verdict ∅ (p ⇒ ∼∼p) = ⟨false, false, true, true, true⟩ := by decide
-- weakening
example : verdict ∅ (p ⇒ q ⇒ p) = ⟨false, false, true, true, true⟩ := by decide
-- contraction
example : verdict ∅ ((p ⇒ p ⇒ q) ⇒ (p ⇒ q)) = ⟨false, false, false, true, true⟩ := by decide
-- contraposition, both directions
example : verdict ∅ ((p ⇒ q) ⇒ (∼q ⇒ ∼p)) = ⟨false, false, true, true, true⟩ := by decide
example : verdict ∅ ((∼q ⇒ ∼p) ⇒ (p ⇒ q)) = ⟨false, false, true, false, true⟩ := by decide
-- Peirce's law
example : verdict ∅ (((p ⇒ q) ⇒ p) ⇒ p) = ⟨false, false, false, false, true⟩ := by decide
-- prelinearity
example : verdict ∅ ((p ⇒ q) ⋎ (q ⇒ p)) = ⟨false, false, true, true, true⟩ := by decide
-- a De Morgan law
example : verdict ∅ (∼(p ⋏ q) ⇒ ∼p ⋎ ∼q) = ⟨false, false, true, true, true⟩ := by decide
-- internal modus ponens
example : verdict ∅ (p ⋏ (p ⇒ q) ⇒ q) = ⟨false, false, false, true, true⟩ := by decide
-- internal explosion
example : verdict ∅ (p ⋏ ∼p ⇒ q) = ⟨false, false, false, true, true⟩ := by decide
-- affirming the consequent is valid nowhere
example : verdict ∅ ((p ⇒ q) ⇒ (q ⇒ p)) = ⟨false, false, false, false, false⟩ := by decide

/-! Entailments. -/

-- modus ponens and modus tollens
example : verdict {p, p ⇒ q} q = ⟨true, true, true, true, true⟩ := by decide
example : verdict {∼q, p ⇒ q} (∼p) = ⟨true, true, true, true, true⟩ := by decide
-- explosion
example : verdict {p ⋏ ∼p} q = ⟨true, true, true, true, true⟩ := by decide
-- disjunctive syllogism
example : verdict {p ⋎ q, ∼p} q = ⟨true, true, true, true, true⟩ := by decide
-- disjunction introduction
example : verdict {p} (p ⋎ q) = ⟨true, false, true, true, true⟩ := by decide
-- absorption
example : verdict {p ⋎ p ⋏ q} p = ⟨true, true, true, true, true⟩ := by decide
-- double negation elimination
example : verdict {∼∼p} p = ⟨true, true, true, false, true⟩ := by decide
-- contraction as a rule
example : verdict {p ⇒ p ⇒ q} (p ⇒ q) = ⟨true, true, false, true, true⟩ := by decide
-- material implication: Kleene's arrow is `¬p ∨ q`, the arrow of Ł₃ is not
example : verdict {p ⇒ q} (∼p ⋎ q) = ⟨true, true, false, false, true⟩ := by decide
example : verdict {∼p ⋎ q} (p ⇒ q) = ⟨true, true, true, true, true⟩ := by decide

/-! Three atoms. -/

example : strongKleene.Entails ↑({P ⇒ Q, Q ⇒ R} : Finset (Formula (Fin 3))) (P ⇒ R) := by decide
example : ¬ weakKleene.Entails ↑({P ⋏ Q ⋎ R} : Finset (Formula (Fin 3))) (P ⋎ Q) := by decide
example : (lukasiewicz 3).Tautology ((P ⇒ Q) ⇒ (Q ⇒ R) ⇒ (P ⇒ R)) := by decide

/-! ### All small formulas -/

/-- All formulas over two atoms with at most the given nesting depth. -/
def upTo : ℕ → List (Formula (Fin 2))
  | 0 => [p, q]
  | n + 1 => upTo n ++ (upTo n).map .neg ++
      (upTo n).flatMap fun φ => (upTo n).flatMap fun ψ => [φ ⋏ ψ, φ ⋎ ψ, φ ⇒ ψ]

/-- Some formulas in implication and negation, up to depth 2. -/
def implicational : List (Formula (Fin 2)) :=
  let l := [p, q, ∼p, ∼q, p ⇒ p, p ⇒ q, q ⇒ p]
  l ++ l.flatMap fun φ => l.map (φ ⇒ ·)

example : (upTo 1).length = 16 := by decide
example : implicational.length = 56 := by decide

-- Neither Kleene logic has a tautology.
example : ∀ φ ∈ implicational, ¬ strongKleene.Tautology φ ∧ ¬ weakKleene.Tautology φ := by decide

-- Classical tautologies are the formulas that are never false in strong Kleene logic.
example : ∀ φ ∈ implicational,
    (classical.Tautology φ ↔ ∀ v : Fin 2 → Three, strongKleene.eval v φ ≠ .f) := by decide

-- Ł₃ and the chain G₃ prove only classical tautologies, and neither contains the other.
example : ∀ φ ∈ implicational, lukasiewiczThree.Tautology φ → classical.Tautology φ := by decide
example : ∀ φ ∈ implicational, (godelChain (Fin 3)).Tautology φ → classical.Tautology φ := by
  decide
example : lukasiewiczThree.Tautology (∼∼p ⇒ p) ∧ ¬ (godelChain (Fin 3)).Tautology (∼∼p ⇒ p) := by
  decide
example : (godelChain (Fin 3)).Tautology (∼(p ⋏ ∼p)) ∧
    ¬ lukasiewiczThree.Tautology (∼(p ⋏ ∼p)) := by decide

-- The three-valued tables and the general definition with `n = 2` have the same tautologies.
example : ∀ φ ∈ implicational, (lukasiewiczThree.Tautology φ ↔ (lukasiewicz 2).Tautology φ) := by
  decide

-- As 2 divides 4, tautologies with five truth values are tautologies with three.
example : ∀ φ ∈ implicational, (lukasiewicz 4).Tautology φ → (lukasiewicz 2).Tautology φ := by
  decide

end ManyValuedLogicTest

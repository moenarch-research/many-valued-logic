/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ManyValuedLogic.LogicalMatrix
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.BoundedOrder.Basic

/-!
# Three truth values: Kleene and Łukasiewicz

This file defines three matrices on the values false, undefined and true. In each of them only
"true" is designated.

* `strongKleene`: S. C. Kleene, *Introduction to Metamathematics* (1952), § 64. A compound is
  undefined only if its classical value depends on the undefined parts.
* `weakKleene`: the weak tables of the same section, which are also the internal connectives of
  Bochvar's logic (1938). A compound with an undefined part is undefined.
* `lukasiewiczThree`: the strong tables, except that `u ⇒ u` is true (J. Łukasiewicz, 1920).

## Main results

* `not_tautology_strongKleene`, `not_tautology_weakKleene`: these logics have no tautologies at all.
* `strongKleene_identity_fails`, `lukasiewiczThree_identity`,
  `lukasiewiczThree_excludedMiddle_fails` and others: what holds and what fails.
* `classical_entails_iff_strongKleene` and its variants: each logic gives back classical logic when
  excluded middle is assumed for the atoms.
* `monotone_eval_strongKleene`, `monotone_eval_weakKleene`: the Kleene connectives are monotone in
  the order of information. `not_monotone_lukasiewiczThree`: Łukasiewicz implication is not.
* `classical_tautology_iff_strongKleene_ne_f`: the classical tautologies are the formulas that are
  never false in strong Kleene logic.
-/

@[expose] public section

namespace ManyValuedLogic

universe u

/-- Three truth values. -/
inductive Three where
  /-- False. -/
  | f
  /-- Undefined, or neither true nor false. -/
  | u
  /-- True. -/
  | t
  deriving DecidableEq, Repr

namespace Three

instance : Fintype Three := ⟨{f, u, t}, fun x => by cases x <;> decide⟩

/-- The order of information: `u` lies below everything, and `f` and `t` are incomparable. This is
not the order of truth `f < u < t`, for which see `lukasiewiczThreeHom`. -/
instance : PartialOrder Three where
  le x y := x = u ∨ x = y
  le_refl _ := .inr rfl
  le_trans := by rintro x y z (rfl | rfl) h; exacts [.inl rfl, h]
  le_antisymm := by rintro x y (rfl | rfl) (h | h) <;> simp_all

/-- In the order of information only the undefined value lies below another one. -/
theorem le_def {x y : Three} : x ≤ y ↔ x = u ∨ x = y := Iff.rfl

instance : DecidableLE Three := fun _ _ => decidable_of_iff _ le_def.symm

instance : OrderBot Three where
  bot := u
  bot_le _ := .inl rfl

/-- The classical truth value as one of three values. -/
def ofBool : Bool → Three
  | false => f
  | true => t

/-- Negation exchanges truth and falsity. -/
def neg : Three → Three
  | f => t
  | u => u
  | t => f

/-- Strong conjunction: false as soon as one conjunct is false. -/
def strongConj : Three → Three → Three
  | f, _ => f
  | _, f => f
  | t, t => t
  | _, _ => u

/-- Strong disjunction: true as soon as one disjunct is true. -/
def strongDisj : Three → Three → Three
  | t, _ => t
  | _, t => t
  | f, f => f
  | _, _ => u

/-- Strong implication: true as soon as the antecedent is false or the consequent true. -/
def strongImp : Three → Three → Three
  | f, _ => t
  | _, t => t
  | t, f => f
  | _, _ => u

/-- Weak conjunction: undefined as soon as one conjunct is undefined. -/
def weakConj : Three → Three → Three
  | u, _ => u
  | _, u => u
  | t, t => t
  | _, _ => f

/-- Weak disjunction: undefined as soon as one disjunct is undefined. -/
def weakDisj : Three → Three → Three
  | u, _ => u
  | _, u => u
  | f, f => f
  | _, _ => t

/-- Weak implication: undefined as soon as one part is undefined. -/
def weakImp : Three → Three → Three
  | u, _ => u
  | _, u => u
  | t, f => f
  | _, _ => t

/-- Łukasiewicz implication: strong implication, except that `u` implies `u`. -/
def lukasiewiczImp : Three → Three → Three
  | u, u => t
  | x, y => strongImp x y

end Three

open Three

/-- Strong Kleene logic K₃. -/
def strongKleene : LogicalMatrix Three where
  neg := neg
  conj := strongConj
  disj := strongDisj
  imp := strongImp
  designated := {t}

/-- Weak Kleene logic, the internal logic of Bochvar. -/
def weakKleene : LogicalMatrix Three where
  neg := neg
  conj := weakConj
  disj := weakDisj
  imp := weakImp
  designated := {t}

/-- Łukasiewicz's three-valued logic Ł₃. -/
def lukasiewiczThree : LogicalMatrix Three where
  neg := neg
  conj := strongConj
  disj := strongDisj
  imp := lukasiewiczImp
  designated := {t}

instance : DecidablePred (· ∈ strongKleene.designated) :=
  inferInstanceAs (DecidablePred (· = t))
instance : DecidablePred (· ∈ weakKleene.designated) :=
  inferInstanceAs (DecidablePred (· = t))
instance : DecidablePred (· ∈ lukasiewiczThree.designated) :=
  inferInstanceAs (DecidablePred (· = t))

variable {Atom : Type u}

/-! ### No tautologies in Kleene logic -/

/-- If all atoms are undefined, then every formula is undefined in the strong Kleene tables. So K₃
has no tautologies. -/
theorem eval_strongKleene_u (φ : Formula Atom) : strongKleene.eval (fun _ => u) φ = u := by
  induction φ <;>
    simp_all [LogicalMatrix.eval, strongKleene, neg, strongConj, strongDisj, strongImp]

/-- If all atoms are undefined, then every formula is undefined in the weak Kleene tables. -/
theorem eval_weakKleene_u (φ : Formula Atom) : weakKleene.eval (fun _ => u) φ = u := by
  induction φ <;> simp_all [LogicalMatrix.eval, weakKleene, neg, weakConj, weakDisj, weakImp]

/-- Strong Kleene logic has no tautologies: every formula is undefined if all atoms are. -/
theorem not_tautology_strongKleene (φ : Formula Atom) : ¬ strongKleene.Tautology φ := fun h =>
  absurd ((eval_strongKleene_u φ).symm.trans (h fun _ => u)) (by decide)

/-- Weak Kleene logic has no tautologies. -/
theorem not_tautology_weakKleene (φ : Formula Atom) : ¬ weakKleene.Tautology φ := fun h =>
  absurd ((eval_weakKleene_u φ).symm.trans (h fun _ => u)) (by decide)

/-! ### Laws that hold and laws that fail

The positive statements are schemes. The negative statements refute the scheme for every choice of
the atoms named. -/

section Laws

variable (φ ψ : Formula Atom) (a b : Atom)

/-- Modus ponens is valid in strong Kleene logic. -/
theorem strongKleene_modusPonens : strongKleene.Entails {φ, φ ⇒ ψ} ψ := fun v hv => by
  have h₁ := hv φ (by simp)
  have h₂ := hv (φ ⇒ ψ) (by simp)
  revert h₁ h₂
  simp only [LogicalMatrix.eval]
  generalize strongKleene.eval v φ = x
  generalize strongKleene.eval v ψ = y
  revert x y; decide

/-- A contradiction entails everything in strong Kleene logic. -/
theorem strongKleene_explosion : strongKleene.Entails {φ ⋏ ∼φ} ψ := fun v hv => by
  have h := hv _ rfl
  revert h
  simp only [LogicalMatrix.eval]
  generalize strongKleene.eval v φ = x
  generalize strongKleene.eval v ψ = y
  revert x y; decide

/-- `a ⇒ a` is not a tautology of strong Kleene logic. As `a` entails `a`, the deduction theorem
fails. -/
theorem strongKleene_identity_fails : ¬ strongKleene.Tautology (.atom a ⇒ .atom a) :=
  not_tautology_strongKleene _

/-- Disjunction introduction fails in weak Kleene logic, but holds in strong Kleene logic. -/
theorem weakKleene_disj_intro_fails (hab : a ≠ b) :
    ¬ weakKleene.Entails {.atom a} (.atom a ⋎ .atom b) := fun h => by
  classical
  have := h (fun c => if c = a then t else u) (by
    rintro _ rfl; simp [LogicalMatrix.eval, weakKleene])
  simp [LogicalMatrix.eval, weakKleene, hab.symm, weakDisj] at this

/-- In the strong Kleene logic a disjunction follows from its first part. -/
theorem strongKleene_disj_intro : strongKleene.Entails {φ} (φ ⋎ ψ) := fun v hv => by
  have h := hv φ rfl
  revert h
  simp only [LogicalMatrix.eval]
  generalize strongKleene.eval v φ = x
  generalize strongKleene.eval v ψ = y
  revert x y; decide

/-- `φ ⇒ φ` is a tautology of Ł₃. -/
theorem lukasiewiczThree_identity : lukasiewiczThree.Tautology (φ ⇒ φ) := fun v => by
  simp only [LogicalMatrix.eval]
  generalize lukasiewiczThree.eval v φ = x
  revert x; decide

/-- Modus ponens is valid in Ł₃. -/
theorem lukasiewiczThree_modusPonens : lukasiewiczThree.Entails {φ, φ ⇒ ψ} ψ := fun v hv => by
  have h₁ := hv φ (by simp)
  have h₂ := hv (φ ⇒ ψ) (by simp)
  revert h₁ h₂
  simp only [LogicalMatrix.eval]
  generalize lukasiewiczThree.eval v φ = x
  generalize lukasiewiczThree.eval v ψ = y
  revert x y; decide

/-- Excluded middle is not a tautology of Ł₃. -/
theorem lukasiewiczThree_excludedMiddle_fails :
    ¬ lukasiewiczThree.Tautology (.atom a ⋎ ∼(.atom a)) := fun h =>
  absurd (h fun _ => u) (show strongDisj u (neg u) ≠ t by decide)

/-- Non-contradiction is not a tautology of Ł₃. -/
theorem lukasiewiczThree_nonContradiction_fails :
    ¬ lukasiewiczThree.Tautology (∼(.atom a ⋏ ∼(.atom a))) := fun h =>
  absurd (h fun _ => u) (show neg (strongConj u (neg u)) ≠ t by decide)

/-- Contraction `(a ⇒ (a ⇒ b)) ⇒ (a ⇒ b)` is not a tautology of Ł₃. -/
theorem lukasiewiczThree_contraction_fails (hab : a ≠ b) : ¬ lukasiewiczThree.Tautology
    ((.atom a ⇒ .atom a ⇒ .atom b) ⇒ (.atom a ⇒ .atom b)) := fun h => by
  classical
  have := h fun c => if c = a then u else f
  simp [LogicalMatrix.eval, lukasiewiczThree, hab.symm, lukasiewiczImp, strongImp] at this

end Laws

/-! ### Classical recovery -/

/-- The classical values form a submatrix of strong Kleene logic. -/
def classicalStrongKleene : LogicalMatrix.StrictHom .classical strongKleene where
  toFun := ofBool
  map_neg := by decide
  map_conj := by decide
  map_disj := by decide
  map_imp := by decide
  mem_designated := by decide

/-- The classical values form a submatrix of weak Kleene logic. -/
def classicalWeakKleene : LogicalMatrix.StrictHom .classical weakKleene where
  toFun := ofBool
  map_neg := by decide
  map_conj := by decide
  map_disj := by decide
  map_imp := by decide
  mem_designated := by decide

/-- The classical values form a submatrix of Ł₃. -/
def classicalLukasiewiczThree : LogicalMatrix.StrictHom .classical lukasiewiczThree where
  toFun := ofBool
  map_neg := by decide
  map_conj := by decide
  map_disj := by decide
  map_imp := by decide
  mem_designated := by decide

section Recovery

variable {Γ : Set (Formula Atom)} {φ : Formula Atom}

/-- Classical logic is strong Kleene logic with excluded middle for atoms. -/
theorem classical_entails_iff_strongKleene : LogicalMatrix.classical.Entails Γ φ ↔
    strongKleene.Entails (Γ ∪ Set.range fun a => .atom a ⋎ ∼(.atom a)) φ :=
  classicalStrongKleene.classical_entails_iff fun
    | f, _ => ⟨false, rfl⟩
    | t, _ => ⟨true, rfl⟩
    | u, h => absurd h (by decide)

/-- Classical logic is weak Kleene logic with excluded middle for atoms. -/
theorem classical_entails_iff_weakKleene : LogicalMatrix.classical.Entails Γ φ ↔
    weakKleene.Entails (Γ ∪ Set.range fun a => .atom a ⋎ ∼(.atom a)) φ :=
  classicalWeakKleene.classical_entails_iff fun
    | f, _ => ⟨false, rfl⟩
    | t, _ => ⟨true, rfl⟩
    | u, h => absurd h (by decide)

/-- Classical logic is Ł₃ with excluded middle for atoms. -/
theorem classical_entails_iff_lukasiewiczThree : LogicalMatrix.classical.Entails Γ φ ↔
    lukasiewiczThree.Entails (Γ ∪ Set.range fun a => .atom a ⋎ ∼(.atom a)) φ :=
  classicalLukasiewiczThree.classical_entails_iff fun
    | f, _ => ⟨false, rfl⟩
    | t, _ => ⟨true, rfl⟩
    | u, h => absurd h (by decide)

end Recovery

/-! ### Monotonicity in the order of information -/

/-- More information about the atoms gives more information about every formula. -/
theorem monotone_eval_strongKleene (φ : Formula Atom) :
    Monotone fun v : Atom → Three => strongKleene.eval v φ := by
  intro v w h
  have op₁ : ∀ x x', x ≤ x' → neg x ≤ neg x' := by decide
  have op₂ : ∀ x x' y y', x ≤ x' → y ≤ y' → strongConj x y ≤ strongConj x' y' ∧
      strongDisj x y ≤ strongDisj x' y' ∧ strongImp x y ≤ strongImp x' y' := by decide
  induction φ with
  | atom a => exact h a
  | neg _ ih => exact op₁ _ _ ih
  | conj _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).1
  | disj _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).2.1
  | imp _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).2.2

/-- The weak Kleene connectives are monotone in the order of information too. -/
theorem monotone_eval_weakKleene (φ : Formula Atom) :
    Monotone fun v : Atom → Three => weakKleene.eval v φ := by
  intro v w h
  have op₁ : ∀ x x', x ≤ x' → neg x ≤ neg x' := by decide
  have op₂ : ∀ x x' y y', x ≤ x' → y ≤ y' → weakConj x y ≤ weakConj x' y' ∧
      weakDisj x y ≤ weakDisj x' y' ∧ weakImp x y ≤ weakImp x' y' := by decide
  induction φ with
  | atom a => exact h a
  | neg _ ih => exact op₁ _ _ ih
  | conj _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).1
  | disj _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).2.1
  | imp _ _ ih₁ ih₂ => exact (op₂ _ _ _ _ ih₁ ih₂).2.2

/-- Łukasiewicz implication is not monotone in the order of information: `a ⇒ b` is true if both
atoms are undefined and can be false otherwise. -/
theorem not_monotone_lukasiewiczThree {a b : Atom} (hab : a ≠ b) :
    ¬ Monotone fun v : Atom → Three => lukasiewiczThree.eval v (.atom a ⇒ .atom b) := fun h => by
  classical
  have := h (show (fun _ => u) ≤ fun c => if c = a then t else f from fun _ => .inl rfl)
  simp [LogicalMatrix.eval, lukasiewiczThree, hab.symm, lukasiewiczImp, strongImp, le_def] at this

/-- The classical tautologies are exactly the formulas that are never false in strong Kleene
logic. -/
theorem classical_tautology_iff_strongKleene_ne_f {φ : Formula Atom} :
    LogicalMatrix.classical.Tautology φ ↔ ∀ v, strongKleene.eval v φ ≠ f := by
  constructor
  · intro h v hv
    let w : Atom → Bool := fun a => decide (v a = t)
    have hvw : v ≤ fun a => ofBool (w a) := fun a => by
      change v a ≤ ofBool (decide (v a = t))
      generalize v a = x
      revert x; decide
    have hw := monotone_eval_strongKleene φ hvw
    have hc : LogicalMatrix.classical.eval w φ = true := h w
    have he := classicalStrongKleene.map_eval w φ
    simp only [hv] at hw
    rw [hc] at he
    exact absurd (hw.trans_eq he.symm) (by decide)
  · intro h w
    have he := classicalStrongKleene.map_eval w φ
    have hw := h fun a => ofBool (w a)
    rcases hb : LogicalMatrix.classical.eval w φ with _ | _
    · rw [hb] at he; exact absurd he.symm hw
    · rfl

end ManyValuedLogic

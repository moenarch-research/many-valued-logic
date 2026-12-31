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

/-- Between consequence relations and closure operators, in both directions: where only premises
follow, the operator changes nothing, and from the operator of a matrix one gets its tautologies. -/
example (Γ : Set ℕ) (φ : Formula ℕ) : (leastConsequence ℕ).closure Γ = Γ ∧
    (ConsequenceRelation.ofClosureOperator (ClosureOperator.id (Set ℕ))).Entails Γ =
      (leastConsequence ℕ).Entails Γ ∧
    ((ConsequenceRelation.ofClosureOperator (classical.consequence ℕ).closure).Entails ∅ φ ↔
      classical.Tautology φ) :=
  ⟨rfl, rfl, classical.entails_empty_iff⟩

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

/-! ### Formulas -/

/-- The atoms of a formula. Each connective is passed, and an atom counts once. -/
example : ((.atom 0 ⇒ ∼(.atom 1)) ⋎ (.atom 2 ⋏ .atom 0) : Formula ℕ).atoms = {0, 1, 2} ∧
    (.atom 4 ⇒ .atom 4 : Formula ℕ).atoms = {4} := by
  constructor <;> ext n <;> simp [Formula.atoms]; tauto

/-- Substitution replaces the atoms by the atoms of what is put in. -/
example (φ : Formula ℕ) (σ : ℕ → Formula ℕ) :
    (φ.subst σ).atoms = ⋃ a ∈ φ.atoms, (σ a).atoms := by
  induction φ with
  | atom a => simp [Formula.subst, Formula.atoms]
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [Formula.subst, Formula.atoms, ih₁, ih₂, Set.biUnion_union]

/-- Repeated antecedents, with three copies, one and none. -/
example (φ ψ : Formula ℕ) : Formula.impPow 3 φ ψ = (φ ⇒ φ ⇒ φ ⇒ ψ) ∧
    Formula.impPow 1 φ ψ = (φ ⇒ ψ) ∧ Formula.impPow 0 φ ψ = ψ := ⟨rfl, rfl, rfl⟩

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

/-- Rational degrees: `¬(1/4)`, two implications, and excluded middle at `1/3`. -/
example : let d : (x : ℚ) → 0 ≤ x → x ≤ 1 → Set.Icc (0 : ℚ) 1 := fun x h₀ h₁ => ⟨x, h₀, h₁⟩
    let q := d (1 / 4) (by norm_num) (by norm_num)
    let r := d (3 / 4) (by norm_num) (by norm_num)
    let s := d (1 / 3) (by norm_num) (by norm_num)
    lukasiewiczRat.neg q = r ∧ (lukasiewiczRat.imp r q : ℚ) = 1 / 2 ∧
    lukasiewiczRat.imp q r ∈ lukasiewiczRat.designated ∧
    (lukasiewiczRat.disj s (lukasiewiczRat.neg s) : ℚ) = 2 / 3 ∧
    r ∉ lukasiewiczRat.designated := by
  intro d q r s
  refine ⟨Subtype.ext ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lukasiewiczRat, d, q, r, s, Set.mem_ofPred_eq] <;> norm_num

/-! ### Comparisons -/

/-- The classical values keep their names in the three-valued logics, and are the first and the last
value in Łukasiewicz logic with two values. The undefined value is not reached. -/
example : classicalStrongKleene.toFun = ofBool ∧ classicalWeakKleene.toFun = ofBool ∧
    classicalLukasiewiczThree.toFun = ofBool ∧
    (∀ x : Three, (∃ b, classicalWeakKleene.toFun b = x) ↔ x ≠ u) ∧
    lukasiewiczOneHom.toFun false = 0 ∧ lukasiewiczOneHom.toFun true = 1 ∧
    Function.Bijective lukasiewiczOneHom.toFun := by
  refine ⟨funext ?_, funext ?_, funext ?_, ?_⟩ <;> decide

/-- So on classical valuations each of the logics computes the classical value. -/
example (φ : Formula ℕ) (v : ℕ → Bool) :
    strongKleene.eval (fun a => ofBool (v a)) φ = ofBool (classical.eval v φ) ∧
    weakKleene.eval (fun a => ofBool (v a)) φ = ofBool (classical.eval v φ) ∧
    lukasiewiczThree.eval (fun a => ofBool (v a)) φ = ofBool (classical.eval v φ) ∧
    ((lukasiewicz 1).eval (fun a => if v a then 1 else 0) φ = 1 ↔ classical.eval v φ = true) := by
  refine ⟨(classicalStrongKleene.map_eval v φ).symm, (classicalWeakKleene.map_eval v φ).symm,
    (classicalLukasiewiczThree.map_eval v φ).symm, ?_⟩
  exact (iff_of_eq (congrArg (· = 1) (lukasiewiczOneHom.map_eval v φ))).symm.trans
    (by cases classical.eval v φ <;> decide)

/-- There is no strict homomorphism in the other direction: `¬u = u`, and no classical value is its
own negation. -/
example : IsEmpty (StrictHom strongKleene classical) ∧ IsEmpty (StrictHom weakKleene classical) :=
  have key : ∀ b : Bool, b ≠ !b := by decide
  ⟨⟨fun h => key _ (h.map_neg u)⟩, ⟨fun h => key _ (h.map_neg u)⟩⟩

/-- The degrees 0, 1/2 and 1 are 0, 2 and 4 quarters. -/
example : (List.finRange 3).map (lukasiewiczMulHom 2 2 (by decide)).toFun = [0, 2, 4] := by decide

/-- A multiple stands for the same rational degree. -/
example (x : Fin 4) : (lukasiewiczRatHom (n := 3 * 5) (by decide)).toFun
    ((lukasiewiczMulHom 3 5 (by decide)).toFun x) =
      (lukasiewiczRatHom (n := 3) (by decide)).toFun x := by
  ext
  simp only [lukasiewiczRatHom, lukasiewiczMulHom]
  push_cast
  ring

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

/-- Intuitionistic derivability is finitary, because a derivation uses finitely many premises. -/
example : (Intuitionistic.consequence ℕ).Finitary := by
  intro Γ φ (h : Intuitionistic Γ φ)
  induction h with
  | @premise φ hφ =>
    exact ⟨{φ}, Set.singleton_subset_iff.mpr hφ, Set.finite_singleton φ, .premise rfl⟩
  | ax hφ => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .ax hφ⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨Γ₁, h₁, hf₁, hd₁⟩ := ih₁
    obtain ⟨Γ₂, h₂, hf₂, hd₂⟩ := ih₂
    exact ⟨Γ₁ ∪ Γ₂, Set.union_subset h₁ h₂, hf₁.union hf₂, Intuitionistic.mp
      ((Intuitionistic.consequence ℕ).mono Set.subset_union_left hd₁)
      ((Intuitionistic.consequence ℕ).mono Set.subset_union_right hd₂)⟩

/-- What follows from `p` and `p ⇒ q`: `q`, and not another atom. -/
example : let Γ : Set (Formula ℕ) := {.atom 0, .atom 0 ⇒ .atom 1}
    .atom 1 ∈ (Intuitionistic.consequence ℕ).closure Γ ∧
    .atom 2 ∉ (Intuitionistic.consequence ℕ).closure Γ := by
  refine ⟨Intuitionistic.mp (.premise (.inr rfl)) (.premise (.inl rfl)), fun h => ?_⟩
  have h : Intuitionistic _ (.atom 2 : Formula ℕ) := h
  have := h.entails_heyting Prop (fun n => n ≠ 2) (by
    rintro _ (rfl | rfl) <;> simp [heyting, LogicalMatrix.eval])
  simp [heyting, LogicalMatrix.eval] at this

end ManyValuedLogicTest

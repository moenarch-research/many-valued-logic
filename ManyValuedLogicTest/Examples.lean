/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ManyValuedLogic

/-! Worked examples. -/

namespace ManyValuedLogicTest

open ManyValuedLogic LogicalMatrix Three

/-! ### Reading truth tables -/

/-- Aristotle's sea battle: "there will be a sea battle or there will not" is undefined in Ł₃ if the
future is open. This was the starting point of Łukasiewicz's logic. -/
example : lukasiewiczThree.eval (fun _ : Unit => u) (.atom () ⋎ ∼(.atom ())) = u := rfl

/-- "If there will be a sea battle, there will be one" is true all the same. -/
example : lukasiewiczThree.eval (fun _ : Unit => u) (.atom () ⇒ .atom ()) = t := rfl

/-- In strong Kleene logic a true disjunct makes the disjunction true. In the weak tables an
undefined part spoils everything. -/
example : strongKleene.eval (fun b : Bool => if b then t else u) (.atom true ⋎ .atom false) = t ∧
    weakKleene.eval (fun b : Bool => if b then t else u) (.atom true ⋎ .atom false) = u :=
  ⟨rfl, rfl⟩

/-- Five truth values: a conditional with antecedent 3/4 and consequent 1/4 has the value 1/2. -/
example : (lukasiewicz 4).eval (fun b : Bool => if b then 3 else 1)
    (.atom true ⇒ .atom false) = 2 := rfl

/-- The sorites in Ł with eleven values: each step `pₖ ⇒ pₖ₊₁` has the value 9/10, the first
premise the value 1, and the last conclusion the value 0. -/
example : let v : Fin 11 → Fin 11 := Fin.rev
    (lukasiewicz 10).eval v (.atom 0) = 10 ∧
      (∀ k : Fin 10, (lukasiewicz 10).eval v (.atom k.castSucc ⇒ .atom k.succ) = 9) ∧
      (lukasiewicz 10).eval v (.atom 10) = 0 := by decide

/-! ### The deduction theorem -/

/-- In Ł₃ the antecedent of the deduction theorem is used twice. Here `¬(p ⇒ ¬p)` follows from `p`,
and `p ⇒ (p ⇒ ¬(p ⇒ ¬p))` is a tautology, but `p ⇒ ¬(p ⇒ ¬p)` is not. -/
example : let p : Formula Unit := .atom ()
    (lukasiewicz 2).Entails ↑({p} : Finset (Formula Unit)) (∼(p ⇒ ∼p)) ∧
      (lukasiewicz 2).Tautology (p ⇒ p ⇒ ∼(p ⇒ ∼p)) ∧
      ¬ (lukasiewicz 2).Tautology (p ⇒ ∼(p ⇒ ∼p)) := by decide

/-! ### Lindenbaum's theorem on a small case -/

/-- `2 ∣ 4`, so tautologies with five values are tautologies with three values. -/
example {φ : Formula ℕ} (h : (lukasiewicz 4).Tautology φ) : lukasiewiczThree.Tautology φ :=
  lukasiewiczThreeHom.tautology (lukasiewicz_tautology_of_dvd (by decide) (by decide) h)

/-- `2 ∤ 3`, so some tautology with four values is not a tautology with three values. -/
example : ∃ φ : Formula Unit, (lukasiewicz 3).Tautology φ ∧ ¬ (lukasiewicz 2).Tautology φ := by
  have := (lukasiewicz_forall_tautology_imp_iff (m := 2) (n := 3) (by decide) (by decide)).not.mpr
    (by decide)
  simpa using this

/-! ### Truth -/

/-- Names for some sentences: a plain truth, a report that it is true, the liar, the truth teller,
and two sentences that speak of each other. -/
inductive Name
  | snow | report | liar | teller | plato | socrates
  deriving DecidableEq

open Name in
/-- "Snow is white." "'Snow is white' is true." "This sentence is not true." "This sentence is
true." Plato: "What Socrates says is true." Socrates: "What Plato says is not true." -/
def sentences : SentenceSystem Unit Name where
  sentence
    | snow => .atom (.inl ())
    | report => .atom (.inr snow)
    | liar => ∼(.atom (.inr liar))
    | teller => .atom (.inr teller)
    | plato => .atom (.inr socrates)
    | socrates => ∼(.atom (.inr plato))

/-- The least fixed point, in which only the first two sentences have a classical value. -/
def value : Name → Three
  | .snow | .report => t
  | _ => u

/-- `value` is the least fixed point of the jump. -/
theorem isLeast_value :
    IsLeast (Function.fixedPoints (sentences.jump fun _ => t)) value := by
  refine ⟨funext fun s => by cases s <;> rfl, fun v hv s => ?_⟩
  have h₁ : t = v .snow := congrFun hv .snow
  have h₂ : v .snow = v .report := congrFun hv .report
  cases s
  · exact .inr h₁
  · exact .inr (h₁.trans h₂)
  all_goals exact .inl rfl

example : sentences.leastFixedPoint (fun _ => t) = value :=
  (sentences.isLeast_leastFixedPoint _).unique isLeast_value

example (v : Name → Three) (hv : v ∈ Function.fixedPoints (sentences.jump fun _ => t)) :
    v .liar = u :=
  sentences.eq_u_of_liar _ rfl hv

/-- The least fixed point is not the only one: the truth teller may as well be true. -/
example : Function.update value .teller t ∈ Function.fixedPoints (sentences.jump fun _ => t) :=
  funext fun s => by cases s <;> rfl

/-! ### Intuitionistic logic -/

/-- A derivation: `p ⋏ q ⇒ q ⋏ p`. -/
example {p q : Formula ℕ} : Intuitionistic ∅ (p ⋏ q ⇒ q ⋏ p) := by
  rw [← Intuitionistic.insert_iff]
  have h : Intuitionistic (insert (p ⋏ q) ∅) (p ⋏ q) := .premise (Set.mem_insert _ _)
  exact ((Intuitionistic.ax (.conjIntro q p)).mp ((Intuitionistic.ax (.conjRight p q)).mp h)).mp
    ((Intuitionistic.ax (.conjLeft p q)).mp h)

/-- The axiom that distributes implication, in the form that Kleene gives it. -/
example {Γ : Set (Formula ℕ)} {φ ψ χ : Formula ℕ} :
    Intuitionistic Γ ((φ ⇒ ψ) ⇒ (φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ χ)) := by
  simp only [← Intuitionistic.insert_iff]
  exact ((Intuitionistic.premise (by simp)).mp (.premise (Set.mem_insert φ _))).mp
    ((Intuitionistic.premise (φ := φ ⇒ ψ) (by simp)).mp (.premise (Set.mem_insert φ _)))

/-- The double negation of excluded middle is derivable. -/
example {Γ : Set (Formula ℕ)} {φ : Formula ℕ} : Intuitionistic Γ (∼∼(φ ⋎ ∼φ)) := by
  have h₁ : Intuitionistic Γ (∼(φ ⋎ ∼φ) ⇒ ∼φ) := by
    rw [← Intuitionistic.insert_iff]
    exact ((Intuitionistic.ax (.negIntro φ (φ ⋎ ∼φ))).mp (.ax (.disjLeft _ _))).mp
      ((Intuitionistic.ax (.weaken _ _)).mp (.premise (Set.mem_insert _ _)))
  have h₂ : Intuitionistic Γ (∼(φ ⋎ ∼φ) ⇒ φ ⋎ ∼φ) := by
    rw [← Intuitionistic.insert_iff] at h₁ ⊢
    exact (Intuitionistic.ax (.disjRight _ _)).mp h₁
  exact ((Intuitionistic.ax (.negIntro _ (φ ⋎ ∼φ))).mp h₂).mp (.identity _)

/-- Disjunctive syllogism is derivable. -/
example {Γ : Set (Formula ℕ)} {φ ψ : Formula ℕ} : Intuitionistic Γ (φ ⋎ ψ ⇒ ∼φ ⇒ ψ) :=
  ((Intuitionistic.ax (.disjElim _ _ _)).mp (by
    simp only [← Intuitionistic.insert_iff]
    exact ((Intuitionistic.ax (.negElim φ ψ)).mp (.premise (Set.mem_insert _ _))).mp
      (.premise (by simp)))).mp (.ax (.weaken _ _))

/-- Peirce's law is not derivable. The chain with three elements refutes it. -/
example : ¬ Intuitionistic ∅ (((.atom 0 ⇒ .atom 1) ⇒ .atom 0) ⇒ .atom 0 : Formula (Fin 2)) :=
  fun h => absurd (h.godelChain_tautology (Fin 3)) (by decide)

/-- Double negation elimination is not derivable. -/
example : ¬ Intuitionistic ∅ (∼∼(.atom 0) ⇒ .atom 0 : Formula (Fin 1)) :=
  fun h => absurd (h.godelChain_tautology (Fin 3)) (by decide)

/-- Prelinearity holds in a chain with four elements. -/
example : (godelChain (Fin 4)).Tautology
    ((.atom 0 ⇒ .atom 1) ⋎ (.atom 1 ⇒ .atom 0) : Formula (Fin 2)) := by decide

/-- Gödel's formula with three atoms. -/
example : Formula.pigeonhole 2 = .equiv (.atom 0) (.atom 1) ⋎ (.equiv (.atom 0) (.atom 2) ⋎
    (.equiv (.atom 1) (.atom 2) ⋎ ∼(.atom 0 ⇒ .atom 0))) := rfl

/-- It is not a theorem of intuitionistic logic, though it is a tautology of the two-element
chain. -/
example : ¬ Intuitionistic ∅ (Formula.pigeonhole 2) :=
  fun h => not_tautology_pigeonhole (by decide) (h.godelChain_tautology _)

end ManyValuedLogicTest

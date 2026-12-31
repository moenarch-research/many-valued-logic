/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ManyValuedLogic.LogicalMatrix
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Heyting.Basic

/-!
# Intuitionistic logic has no finite truth table

K. Gödel, *Zum intuitionistischen Aussagenkalkül* (1932), proves two things. Intuitionistic
propositional logic is not the logic of any finite matrix, and there are infinitely many logics
between intuitionistic and classical logic. This file proves both.

Intuitionistic logic is given by a Hilbert system. Its axioms are those of S. C. Kleene,
*Introduction to Metamathematics* (1952), in which `¬φ ⇒ (φ ⇒ ψ)` stands in place of double negation
elimination. There is one small change: Kleene has `(φ ⇒ ψ) ⇒ (φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ χ)`, and here the
two antecedents of this axiom are exchanged.

## Main results

* `Intuitionistic.entails_heyting`: the system is sound for all Heyting algebras.
* `Intuitionistic.not_exists_finite_matrix`: no matrix with finitely many truth values has exactly
  the theorems of intuitionistic logic as its tautologies.
* `godelChain_tautology_iff_iff`: the finite Gödel chains with different numbers of elements have
  different tautologies. By `Intuitionistic.godelChain_tautology` and
  `classical_tautology_of_godelChain` all of these logics lie between intuitionistic and classical
  logic.
-/

@[expose] public section

namespace ManyValuedLogic

universe u v

variable {Atom : Type u}

/-- The axioms of intuitionistic propositional logic. -/
inductive IntuitionisticAxiom : Formula Atom → Prop
  /-- Weakening. -/
  | weaken (φ ψ : Formula Atom) : IntuitionisticAxiom (φ ⇒ ψ ⇒ φ)
  /-- Distribution of implication over itself. -/
  | distrib (φ ψ χ : Formula Atom) :
      IntuitionisticAxiom ((φ ⇒ ψ ⇒ χ) ⇒ (φ ⇒ ψ) ⇒ (φ ⇒ χ))
  /-- Conjunction introduction. -/
  | conjIntro (φ ψ : Formula Atom) : IntuitionisticAxiom (φ ⇒ ψ ⇒ φ ⋏ ψ)
  /-- Left conjunction elimination. -/
  | conjLeft (φ ψ : Formula Atom) : IntuitionisticAxiom (φ ⋏ ψ ⇒ φ)
  /-- Right conjunction elimination. -/
  | conjRight (φ ψ : Formula Atom) : IntuitionisticAxiom (φ ⋏ ψ ⇒ ψ)
  /-- Left disjunction introduction. -/
  | disjLeft (φ ψ : Formula Atom) : IntuitionisticAxiom (φ ⇒ φ ⋎ ψ)
  /-- Right disjunction introduction. -/
  | disjRight (φ ψ : Formula Atom) : IntuitionisticAxiom (ψ ⇒ φ ⋎ ψ)
  /-- Disjunction elimination. -/
  | disjElim (φ ψ χ : Formula Atom) :
      IntuitionisticAxiom ((φ ⇒ χ) ⇒ (ψ ⇒ χ) ⇒ (φ ⋎ ψ ⇒ χ))
  /-- Negation introduction. -/
  | negIntro (φ ψ : Formula Atom) : IntuitionisticAxiom ((φ ⇒ ψ) ⇒ (φ ⇒ ∼ψ) ⇒ ∼φ)
  /-- Negation elimination. -/
  | negElim (φ ψ : Formula Atom) : IntuitionisticAxiom (∼φ ⇒ φ ⇒ ψ)

/-- Derivability from a set of premises in intuitionistic propositional logic. -/
inductive Intuitionistic (Γ : Set (Formula Atom)) : Formula Atom → Prop
  /-- Premises are derivable. -/
  | premise {φ : Formula Atom} : φ ∈ Γ → Intuitionistic Γ φ
  /-- Axioms are derivable. -/
  | ax {φ : Formula Atom} : IntuitionisticAxiom φ → Intuitionistic Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} :
      Intuitionistic Γ (φ ⇒ ψ) → Intuitionistic Γ φ → Intuitionistic Γ ψ

/-! ### Soundness for Heyting algebras -/

/-- The matrix of a Heyting algebra, with the greatest element designated. -/
def heyting (H : Type v) [HeytingAlgebra H] : LogicalMatrix H where
  neg := (·ᶜ)
  conj := (· ⊓ ·)
  disj := (· ⊔ ·)
  imp := (· ⇨ ·)
  designated := {⊤}

/-- The axioms have the value `⊤` in every Heyting algebra. -/
theorem IntuitionisticAxiom.eval_heyting {φ : Formula Atom} (h : IntuitionisticAxiom φ)
    {H : Type v} [HeytingAlgebra H] (v : Atom → H) : (heyting H).eval v φ = ⊤ := by
  have mem (x y : H) : (heyting H).imp x y = ⊤ ↔ x ≤ y := himp_eq_top_iff
  cases h <;> simp only [LogicalMatrix.eval, mem] <;> dsimp only [heyting]
  case weaken => exact le_himp
  case distrib φ ψ χ =>
    have key (x y z : H) : (x ⇨ y ⇨ z) ≤ (x ⇨ y) ⇨ (x ⇨ z) := by
      rw [le_himp_iff, le_himp_iff]
      calc (x ⇨ y ⇨ z) ⊓ (x ⇨ y) ⊓ x ≤ (y ⇨ z) ⊓ y :=
            le_inf ((inf_le_inf_right x inf_le_left).trans himp_inf_le)
              ((inf_le_inf_right x inf_le_right).trans himp_inf_le)
        _ ≤ z := himp_inf_le
    exact key _ _ _
  case conjIntro => exact le_himp_iff.mpr le_rfl
  case conjLeft => exact inf_le_left
  case conjRight => exact inf_le_right
  case disjLeft => exact le_sup_left
  case disjRight => exact le_sup_right
  case disjElim => rw [le_himp_iff, sup_himp_distrib]
  case negIntro φ ψ =>
    rw [le_himp_iff, ← himp_inf_distrib, inf_compl_self, himp_bot]
  case negElim => exact compl_le_himp

namespace Intuitionistic

variable {Γ Δ : Set (Formula Atom)} {φ ψ : Formula Atom}

/-- Derivability is a consequence relation in Tarski's sense. -/
def consequence (Atom : Type u) : ConsequenceRelation (Formula Atom) where
  Entails := Intuitionistic
  refl := premise
  cut h hφ := by
    induction hφ with
    | premise hψ => exact h _ hψ
    | ax hψ => exact ax hψ
    | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂

/-- Every formula implies itself. -/
theorem identity (φ : Formula Atom) : Intuitionistic Γ (φ ⇒ φ) :=
  ((ax (.distrib φ (φ ⇒ φ) φ)).mp (ax (.weaken φ (φ ⇒ φ)))).mp (ax (.weaken φ φ))

/-- The deduction theorem. -/
theorem insert_iff : Intuitionistic (insert φ Γ) ψ ↔ Intuitionistic Γ (φ ⇒ ψ) := by
  constructor
  · intro h
    induction h with
    | premise hψ =>
      rcases hψ with rfl | hψ
      · exact identity _
      · exact (ax (.weaken _ _)).mp (premise hψ)
    | ax hψ => exact (ax (.weaken _ _)).mp (ax hψ)
    | mp _ _ ih₁ ih₂ => exact ((ax (.distrib _ _ _)).mp ih₁).mp ih₂
  · exact fun h => ((consequence Atom).mono (Set.subset_insert φ Γ) h).mp
      (premise (Set.mem_insert φ Γ))

/-- Intuitionistic logic is sound for every Heyting algebra. -/
theorem entails_heyting (h : Intuitionistic Γ φ) (H : Type v) [HeytingAlgebra H] :
    (heyting H).Entails Γ φ := by
  intro v hv
  change (heyting H).eval v φ = ⊤
  induction h with
  | premise hψ => exact hv _ hψ
  | ax hψ => exact hψ.eval_heyting v
  | mp _ _ ih₁ ih₂ =>
    have := himp_eq_top_iff.mp ih₁
    rwa [ih₂, top_le_iff] at this

/-- Theorems of intuitionistic logic are tautologies of every Heyting algebra. -/
theorem tautology_heyting (h : Intuitionistic ∅ φ) (H : Type v) [HeytingAlgebra H] :
    (heyting H).Tautology φ :=
  (LogicalMatrix.entails_empty_iff _).mp (h.entails_heyting H)

end Intuitionistic

/-! ### Gödel chains -/

/-- The matrix of a chain with least and greatest element, in the style of Gödel: `x ⇒ y` is `⊤` if
`x ≤ y` and `y` otherwise, and `¬x` is `⊤` for `x = ⊥` and `⊥` otherwise. -/
def godelChain (α : Type v) [LinearOrder α] [BoundedOrder α] : LogicalMatrix α where
  neg x := if x = ⊥ then ⊤ else ⊥
  conj := min
  disj := max
  imp x y := if x ≤ y then ⊤ else y
  designated := {⊤}

instance (α : Type v) [LinearOrder α] [BoundedOrder α] :
    DecidablePred (· ∈ (godelChain α).designated) :=
  inferInstanceAs (DecidablePred (· = (⊤ : α)))

/-- Theorems of intuitionistic logic are tautologies of every Gödel chain. -/
theorem Intuitionistic.godelChain_tautology {φ : Formula Atom} (h : Intuitionistic ∅ φ)
    (α : Type v) [LinearOrder α] [BoundedOrder α] : (godelChain α).Tautology φ :=
  letI := LinearOrder.toBiheytingAlgebra α
  h.tautology_heyting α

/-- Tautologies of a Gödel chain with at least two elements are classical tautologies. -/
theorem classical_tautology_of_godelChain {φ : Formula Atom} (α : Type v) [LinearOrder α]
    [BoundedOrder α] [Nontrivial α] (h : (godelChain α).Tautology φ) :
    LogicalMatrix.classical.Tautology φ :=
  LogicalMatrix.StrictHom.tautology (N := godelChain α)
    { toFun b := if b then ⊤ else ⊥
      map_neg := by simp [LogicalMatrix.classical, godelChain]
      map_conj := by simp [LogicalMatrix.classical, godelChain]
      map_disj := by simp [LogicalMatrix.classical, godelChain]
      map_imp := by simp [LogicalMatrix.classical, godelChain]
      mem_designated := by simp [LogicalMatrix.classical, godelChain] } h

/-! ### Gödel's formulas -/

namespace Formula

/-- The disjunction of a list of formulas. The empty disjunction is an absurdity. -/
def bigDisj : List (Formula ℕ) → Formula ℕ
  | [] => ∼(.atom 0 ⇒ .atom 0)
  | φ :: l => φ ⋎ bigDisj l

/-- Gödel's formula: the disjunction of all `pᵢ ⇔ pⱼ` with `i < j ≤ n`. It says that two of the
propositions `p₀, …, pₙ` are equivalent. Gödel's own formula lacks the absurdity that
`bigDisj` puts at the end. It has the least value in every Gödel chain. -/
def pigeonhole (n : ℕ) : Formula ℕ :=
  bigDisj ((List.range (n + 1)).flatMap fun j =>
    (List.range j).map fun i => equiv (.atom i) (.atom j))

end Formula

open Formula

/-- A disjunction is derivable, after a substitution, if one of its members is. -/
theorem Intuitionistic.subst_bigDisj {Γ : Set (Formula Atom)} {l : List (Formula ℕ)}
    {φ : Formula ℕ} (hφ : φ ∈ l) {σ : ℕ → Formula Atom} (h : Intuitionistic Γ (φ.subst σ)) :
    Intuitionistic Γ ((bigDisj l).subst σ) := by
  induction l with
  | nil => simp at hφ
  | cons ψ l ih =>
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact (ax (.disjLeft _ _)).mp h
    · exact (ax (.disjRight _ _)).mp (ih hφ)

/-- If all theorems of intuitionistic logic are tautologies of a matrix with at most `n` truth
values, then Gödel's formula with `n + 1` atoms is a tautology of that matrix. -/
theorem tautology_pigeonhole {V : Type v} [Fintype V] (M : LogicalMatrix V)
    (hM : ∀ φ : Formula ℕ, Intuitionistic ∅ φ → M.Tautology φ) {n : ℕ}
    (hn : Fintype.card V ≤ n) : M.Tautology (pigeonhole n) := by
  intro v
  obtain ⟨i, j, hij, hv⟩ : ∃ i j : Fin (n + 1), i < j ∧ v i = v j := by
    obtain ⟨i, j, hne, hv⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (n + 1) => v i) (by simpa using Nat.lt_succ_of_le hn)
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨i, j, h, hv⟩, ⟨j, i, h, hv.symm⟩]
  -- Identify `pⱼ` with `pᵢ`. This does not change the value, and it gives a theorem.
  let σ : ℕ → Formula ℕ := fun a => if a = j then .atom i else .atom a
  have hσ : (fun a => M.eval v (σ a)) = v := funext fun a => by
    by_cases ha : a = j
    · simpa [σ, ha, LogicalMatrix.eval] using hv
    · simp [σ, ha, LogicalMatrix.eval]
  have hthm : Intuitionistic ∅ ((pigeonhole n).subst σ) := by
    refine Intuitionistic.subst_bigDisj (φ := equiv (.atom i) (.atom j)) ?_ ?_
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨j, j.2, i, hij, rfl⟩
    · have hne : (i : ℕ) ≠ j := by omega
      simp only [equiv, subst, σ, ite_true, hne, ite_false]
      exact ((Intuitionistic.ax (.conjIntro _ _)).mp (.identity _)).mp (.identity _)
  have := hM _ hthm v
  rwa [LogicalMatrix.eval_subst, hσ] at this

/-- Gödel's formula with `n + 1` atoms is not a tautology of the chain with `n + 1` elements. -/
theorem not_tautology_pigeonhole {n : ℕ} (hn : 0 < n) :
    ¬ (godelChain (Fin (n + 1))).Tautology (pigeonhole n) := by
  intro h
  let v : ℕ → Fin (n + 1) := fun a => Fin.ofNat (n + 1) a
  have key : ∀ l : List (Formula ℕ), (∀ φ ∈ l, (godelChain (Fin (n + 1))).eval v φ < ⊤) →
      (godelChain (Fin (n + 1))).eval v (bigDisj l) < ⊤ := by
    have : NeZero n := ⟨hn.ne'⟩
    intro l hl
    induction l with
    | nil => simp [bigDisj, LogicalMatrix.eval, godelChain, bot_lt_top]
    | cons φ l ih =>
      exact max_lt (hl φ List.mem_cons_self) (ih fun ψ hψ => hl ψ (List.mem_cons_of_mem φ hψ))
  refine (key _ fun φ hφ => ?_).ne (h v)
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hφ
  obtain ⟨j, hj, i, hij, rfl⟩ := hφ
  have hlt : v i < v j := by
    simp only [v, Fin.lt_def, Fin.val_ofNat]
    rwa [Nat.mod_eq_of_lt (hij.trans hj), Nat.mod_eq_of_lt hj]
  refine (min_le_right _ _).trans_lt ?_
  simp only [LogicalMatrix.eval, godelChain, hlt.not_ge, ite_false]
  exact hlt.trans_le le_top

/-- Intuitionistic propositional logic is not the logic of a finite matrix (Gödel 1932): no matrix
with finitely many truth values has exactly the intuitionistic theorems as tautologies. -/
theorem Intuitionistic.not_exists_finite_matrix {V : Type v} [Finite V] (M : LogicalMatrix V) :
    ¬ ∀ φ : Formula ℕ, M.Tautology φ ↔ Intuitionistic ∅ φ := by
  intro h
  have := Fintype.ofFinite V
  have hthm := (h _).mp (tautology_pigeonhole M (fun φ => (h φ).mpr)
    (Nat.le_succ (Fintype.card V)))
  exact not_tautology_pigeonhole (Nat.succ_pos _) (hthm.godelChain_tautology _)

/-- Gödel chains with different finite numbers of elements have different tautologies. So there are
infinitely many logics between intuitionistic and classical logic (Gödel 1932). -/
theorem godelChain_tautology_iff_iff {m n : ℕ} :
    (∀ φ : Formula ℕ, (godelChain (Fin (m + 1))).Tautology φ ↔
      (godelChain (Fin (n + 1))).Tautology φ) ↔ m = n := by
  refine ⟨fun h => ?_, by rintro rfl _; rfl⟩
  have key {k l : ℕ} (hkl : k < l) : (godelChain (Fin (k + 1))).Tautology (pigeonhole l) ∧
      ¬ (godelChain (Fin (l + 1))).Tautology (pigeonhole l) :=
    ⟨tautology_pigeonhole _ (fun _ hφ => hφ.godelChain_tautology _) (by simp; omega),
      not_tautology_pigeonhole (by omega)⟩
  rcases lt_trichotomy m n with hlt | heq | hlt
  · exact absurd ((h _).mp (key hlt).1) (key hlt).2
  · exact heq
  · exact absurd ((h _).mpr (key hlt).1) (key hlt).2

/-- Excluded middle is not a theorem of intuitionistic logic. -/
theorem Intuitionistic.not_excludedMiddle (a : Atom) :
    ¬ Intuitionistic ∅ (.atom a ⋎ ∼(.atom a)) := fun h =>
  absurd (h.godelChain_tautology (Fin 3) fun _ => 1)
    (show max (1 : Fin 3) (if (1 : Fin 3) = ⊥ then ⊤ else ⊥) ≠ ⊤ by decide)

end ManyValuedLogic

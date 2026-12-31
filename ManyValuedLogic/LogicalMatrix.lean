/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ManyValuedLogic.Consequence
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Basic

/-!
# Logical matrices

A logical matrix is an algebra of truth values together with a set of designated values, the values
that count as holding. It determines a consequence relation: `φ` follows from `Γ` if every
valuation that designates all of `Γ` designates `φ`.

See S. Gottwald, *A Treatise on Many-Valued Logics* (2001), or G. Malinowski, *Many-Valued Logics*
(1993). The literature allows any signature. Here the signature is fixed: negation, conjunction,
disjunction and implication, all of them primitive.

## Main results

* `LogicalMatrix.consequence`: matrix consequence is a consequence relation in Tarski's sense.
* `LogicalMatrix.Entails.subst`: it is structural, which means closed under substitution.
* `LogicalMatrix.finitary`: with finitely many truth values it is finitary, for any set of atoms and
  premises. The proof uses Tychonoff's theorem.
* `LogicalMatrix.StrictHom.entails`, `LogicalMatrix.StrictHom.entails_iff`: comparison of matrices.
* `LogicalMatrix.StrictHom.classical_entails_iff`: a general form of classical recovery. If a matrix
  extends the two classical values, and an instance of excluded middle holds only for classical
  values, then classical consequence is matrix consequence from excluded middle for atoms.
-/

@[expose] public section

namespace ManyValuedLogic

universe u v w

/-- Propositional formulas over a type of atoms. All four connectives are primitive, because in
many-valued logics they are not interdefinable in the usual way. -/
inductive Formula (Atom : Type u) : Type u where
  /-- An atomic formula. -/
  | atom (a : Atom) : Formula Atom
  /-- Negation. -/
  | neg (φ : Formula Atom) : Formula Atom
  /-- Conjunction. -/
  | conj (φ ψ : Formula Atom) : Formula Atom
  /-- Disjunction. -/
  | disj (φ ψ : Formula Atom) : Formula Atom
  /-- Implication. -/
  | imp (φ ψ : Formula Atom) : Formula Atom
  deriving DecidableEq, Repr

@[inherit_doc] scoped prefix:75 "∼" => Formula.neg
@[inherit_doc] scoped infixl:69 " ⋏ " => Formula.conj
@[inherit_doc] scoped infixl:68 " ⋎ " => Formula.disj
@[inherit_doc] scoped infixr:60 " ⇒ " => Formula.imp

namespace Formula

variable {Atom : Type u} {Atom' : Type v}

/-- The biconditional, as a conjunction of two implications. -/
def equiv (φ ψ : Formula Atom) : Formula Atom := (φ ⇒ ψ) ⋏ (ψ ⇒ φ)

/-- Replace every atom by a formula. -/
def subst (σ : Atom → Formula Atom') : Formula Atom → Formula Atom'
  | atom a => σ a
  | ∼φ => ∼(φ.subst σ)
  | φ ⋏ ψ => φ.subst σ ⋏ ψ.subst σ
  | φ ⋎ ψ => φ.subst σ ⋎ ψ.subst σ
  | φ ⇒ ψ => φ.subst σ ⇒ ψ.subst σ

/-- The atoms that occur in a formula. -/
def atoms : Formula Atom → Set Atom
  | atom a => {a}
  | ∼φ => φ.atoms
  | φ ⋏ ψ => φ.atoms ∪ ψ.atoms
  | φ ⋎ ψ => φ.atoms ∪ ψ.atoms
  | φ ⇒ ψ => φ.atoms ∪ ψ.atoms

/-- A formula has finitely many atoms. -/
theorem finite_atoms (φ : Formula Atom) : φ.atoms.Finite := by
  induction φ with
  | atom a => exact Set.finite_singleton a
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ih₁.union ih₂

end Formula

/-- A logical matrix: an operation on the truth values for each connective, and the set of
designated values. -/
structure LogicalMatrix (V : Type v) where
  /-- The truth function of negation. -/
  neg : V → V
  /-- The truth function of conjunction. -/
  conj : V → V → V
  /-- The truth function of disjunction. -/
  disj : V → V → V
  /-- The truth function of implication. -/
  imp : V → V → V
  /-- The values that count as holding. -/
  designated : Set V

namespace LogicalMatrix

variable {Atom : Type u} {Atom' : Type*} {V : Type v} {W : Type w}

/-- The value of a formula under a valuation of the atoms. -/
def eval (M : LogicalMatrix V) (v : Atom → V) : Formula Atom → V
  | .atom a => v a
  | ∼φ => M.neg (M.eval v φ)
  | φ ⋏ ψ => M.conj (M.eval v φ) (M.eval v ψ)
  | φ ⋎ ψ => M.disj (M.eval v φ) (M.eval v ψ)
  | φ ⇒ ψ => M.imp (M.eval v φ) (M.eval v ψ)

/-- Matrix consequence: every valuation that designates all premises designates the conclusion. -/
def Entails (M : LogicalMatrix V) (Γ : Set (Formula Atom)) (φ : Formula Atom) : Prop :=
  ∀ v : Atom → V, (∀ ψ ∈ Γ, M.eval v ψ ∈ M.designated) → M.eval v φ ∈ M.designated

/-- A tautology of a matrix is designated under every valuation. -/
def Tautology (M : LogicalMatrix V) (φ : Formula Atom) : Prop :=
  ∀ v : Atom → V, M.eval v φ ∈ M.designated

variable (M : LogicalMatrix V)

/-- What follows from no premises is what is a tautology. -/
theorem entails_empty_iff {φ : Formula Atom} : M.Entails ∅ φ ↔ M.Tautology φ :=
  ⟨fun h v => h v (by simp), fun h v _ => h v⟩

/-- Matrix consequence is a consequence relation in Tarski's sense, for every matrix. -/
def consequence (Atom : Type u) : ConsequenceRelation (Formula Atom) where
  Entails := M.Entails
  refl h _ hv := hv _ h
  cut h hφ v hv := hφ v fun ψ hψ => h ψ hψ v hv

/-- The value of a formula depends only on the atoms that occur in it. -/
theorem eval_congr {v w : Atom → V} {φ : Formula Atom} (h : ∀ a ∈ φ.atoms, v a = w a) :
    M.eval v φ = M.eval w φ := by
  induction φ with
  | atom a => exact h a rfl
  | neg _ ih => exact congrArg M.neg (ih h)
  | conj _ _ ih₁ ih₂ | disj _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ =>
    simp only [eval, ih₁ fun a ha => h a (.inl ha), ih₂ fun a ha => h a (.inr ha)]

/-- Substitution lemma: substituting first is the same as evaluating the substituted formulas. -/
theorem eval_subst (σ : Atom → Formula Atom') (v : Atom' → V) (φ : Formula Atom) :
    M.eval v (φ.subst σ) = M.eval (fun a => M.eval v (σ a)) φ := by
  induction φ <;> simp_all [eval, Formula.subst]

variable {M}

/-- Matrix consequence is structural: it is closed under substitution. -/
theorem Entails.subst {Γ : Set (Formula Atom)} {φ : Formula Atom} (h : M.Entails Γ φ)
    (σ : Atom → Formula Atom') : M.Entails (Formula.subst σ '' Γ) (φ.subst σ) := fun v hv => by
  rw [eval_subst]
  refine h _ fun ψ hψ => ?_
  rw [← eval_subst]
  exact hv _ ⟨ψ, hψ, rfl⟩

/-- Substitution instances of tautologies are tautologies. -/
theorem Tautology.subst {φ : Formula Atom} (h : M.Tautology φ) (σ : Atom → Formula Atom') :
    M.Tautology (φ.subst σ) := fun v => by
  rw [eval_subst]; exact h _

variable (M)

/-! ### Finitely many truth values -/

/-- Compactness: consequence in a matrix with finitely many truth values is finitary. There is no
condition on the number of atoms. -/
theorem finitary [Finite V] : (M.consequence Atom).Finitary := by
  intro Γ φ h
  let : TopologicalSpace V := ⊥
  have : DiscreteTopology V := ⟨rfl⟩
  have cont (ψ : Formula Atom) : Continuous fun v : Atom → V => M.eval v ψ := by
    have op₂ (f : V → V → V) {g₁ g₂ : (Atom → V) → V} (h₁ : Continuous g₁) (h₂ : Continuous g₂) :
        Continuous fun v => f (g₁ v) (g₂ v) :=
      (continuous_of_discreteTopology (f := fun p : V × V => f p.1 p.2)).comp (h₁.prodMk h₂)
    induction ψ with
    | atom a => exact continuous_apply a
    | neg _ ih => exact (continuous_of_discreteTopology (f := M.neg)).comp ih
    | conj _ _ ih₁ ih₂ => exact op₂ M.conj ih₁ ih₂
    | disj _ _ ih₁ ih₂ => exact op₂ M.disj ih₁ ih₂
    | imp _ _ ih₁ ih₂ => exact op₂ M.imp ih₁ ih₂
  have closed (ψ : Formula Atom) (D : Set V) : IsClosed {v : Atom → V | M.eval v ψ ∈ D} :=
    (isClosed_discrete D).preimage (cont ψ)
  by_contra! hno
  obtain ⟨v, hv, hΓ⟩ := (closed φ M.designatedᶜ).isCompact.inter_iInter_nonempty
    (fun ψ : Γ => {v : Atom → V | M.eval v ψ.1 ∈ M.designated}) (fun ψ => closed ψ.1 _) fun s => by
      have := hno (Subtype.val '' (s : Set Γ)) (by simp) (s.finite_toSet.image _)
      simp only [consequence, Entails, not_forall] at this
      obtain ⟨v, hv, hφ⟩ := this
      exact ⟨v, hφ, Set.mem_iInter₂.mpr fun ψ hψ => hv _ ⟨ψ, hψ, rfl⟩⟩
  exact hv (h v fun ψ hψ => Set.mem_iInter.mp hΓ ⟨ψ, hψ⟩)

section Decidable

variable [Fintype Atom] [DecidableEq Atom] [Fintype V] [DecidablePred (· ∈ M.designated)]

/-- Truth tables decide whether a formula is a tautology. -/
instance (φ : Formula Atom) : Decidable (M.Tautology φ) :=
  inferInstanceAs (Decidable (∀ v : Atom → V, M.eval v φ ∈ M.designated))

/-- Truth tables decide consequence from finitely many premises. -/
instance (Γ : Finset (Formula Atom)) (φ : Formula Atom) : Decidable (M.Entails ↑Γ φ) :=
  inferInstanceAs (Decidable (∀ v : Atom → V,
    (∀ ψ ∈ Γ, M.eval v ψ ∈ M.designated) → M.eval v φ ∈ M.designated))

end Decidable

/-! ### Comparison of matrices -/

variable (N : LogicalMatrix W)

/-- A strict homomorphism preserves the operations, and it preserves and reflects designation. -/
structure StrictHom where
  /-- The underlying map on truth values. -/
  toFun : V → W
  /-- Negation is preserved. -/
  map_neg : ∀ x, toFun (M.neg x) = N.neg (toFun x)
  /-- Conjunction is preserved. -/
  map_conj : ∀ x y, toFun (M.conj x y) = N.conj (toFun x) (toFun y)
  /-- Disjunction is preserved. -/
  map_disj : ∀ x y, toFun (M.disj x y) = N.disj (toFun x) (toFun y)
  /-- Implication is preserved. -/
  map_imp : ∀ x y, toFun (M.imp x y) = N.imp (toFun x) (toFun y)
  /-- Exactly the designated values are sent to designated values. -/
  mem_designated : ∀ x, toFun x ∈ N.designated ↔ x ∈ M.designated

namespace StrictHom

variable {M N} (h : StrictHom M N)
include h

/-- A strict homomorphism commutes with the evaluation of formulas. -/
theorem map_eval (v : Atom → V) (φ : Formula Atom) :
    h.toFun (M.eval v φ) = N.eval (fun a => h.toFun (v a)) φ := by
  induction φ <;> simp_all [eval, h.map_neg, h.map_conj, h.map_disj, h.map_imp]

/-- Consequence is inherited along a strict homomorphism, in particular by submatrices. -/
theorem entails {Γ : Set (Formula Atom)} {φ : Formula Atom} (hN : N.Entails Γ φ) :
    M.Entails Γ φ := fun v hv => by
  rw [← h.mem_designated, h.map_eval]
  refine hN _ fun ψ hψ => ?_
  rw [← h.map_eval, h.mem_designated]
  exact hv ψ hψ

/-- If there is a strict homomorphism from `M` to `N`, then the tautologies of `N` are tautologies
of `M`. -/
theorem tautology {φ : Formula Atom} (hN : N.Tautology φ) : M.Tautology φ :=
  M.entails_empty_iff.mp (h.entails (N.entails_empty_iff.mpr hN))

/-- A surjective strict homomorphism does not change consequence. -/
theorem entails_iff (hs : Function.Surjective h.toFun) {Γ : Set (Formula Atom)}
    {φ : Formula Atom} : M.Entails Γ φ ↔ N.Entails Γ φ := by
  refine ⟨fun hM v hv => ?_, h.entails⟩
  obtain ⟨w, rfl⟩ : ∃ w : Atom → V, (fun a => h.toFun (w a)) = v :=
    ⟨fun a => (hs (v a)).choose, funext fun a => (hs (v a)).choose_spec⟩
  rw [← h.map_eval, h.mem_designated]
  refine hM w fun ψ hψ => ?_
  rw [← h.mem_designated, h.map_eval]
  exact hv ψ hψ

end StrictHom

/-! ### The two-valued matrix and classical recovery -/

/-- The classical matrix: two truth values, `true` designated. -/
def classical : LogicalMatrix Bool where
  neg := not
  conj := and
  disj := or
  imp x y := !x || y
  designated := {true}

instance : DecidablePred (· ∈ classical.designated) :=
  inferInstanceAs (DecidablePred (· = true))

variable {N}

/-- Classical recovery. Let a matrix extend the classical one, and let `x ∨ ¬x` be designated only
for the two classical values. Then a conclusion follows classically iff it follows in the matrix
when excluded middle for all atoms is added to the premises. -/
theorem StrictHom.classical_entails_iff (h : StrictHom classical N)
    (hN : ∀ x, N.disj x (N.neg x) ∈ N.designated → x ∈ Set.range h.toFun)
    {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    classical.Entails Γ φ ↔
      N.Entails (Γ ∪ Set.range fun a => .atom a ⋎ ∼(.atom a)) φ := by
  constructor
  · intro hc v hv
    choose w hw using fun a => hN (v a) (hv (.atom a ⋎ ∼(.atom a)) (.inr ⟨a, rfl⟩))
    obtain rfl : (fun a => h.toFun (w a)) = v := funext hw
    rw [← h.map_eval, h.mem_designated]
    refine hc w fun ψ hψ => ?_
    rw [← h.mem_designated, h.map_eval]
    exact hv ψ (.inl hψ)
  · refine fun hn => (classical.consequence Atom).cut ?_ (h.entails hn)
    rintro ψ (hψ | ⟨a, rfl⟩)
    · exact (classical.consequence Atom).refl hψ
    · intro v _
      change (v a || !v a) = true
      simp

end LogicalMatrix

end ManyValuedLogic

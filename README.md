# many-valued-logic

[![CI](https://github.com/moenarch-research/many-valued-logic/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/many-valued-logic/actions/workflows/ci.yml)

Many-valued propositional logic by logical matrices, in Lean 4 on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/many-valued-logic/)** · [all definitions and theorems](https://moenarch-research.github.io/many-valued-logic/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`ManyValuedLogic.Consequence`](ManyValuedLogic/Consequence.lean) | Tarski’s consequence relations; they are the same thing as closure operators on sets of formulas |
| [`ManyValuedLogic.LogicalMatrix`](ManyValuedLogic/LogicalMatrix.lean) | formulas, matrices and matrix consequence; structurality; compactness for finitely many truth values; homomorphisms; the classical matrix and a general theorem on classical recovery |
| [`ManyValuedLogic.Kleene`](ManyValuedLogic/Kleene.lean) | strong Kleene logic K₃, weak Kleene logic and Łukasiewicz’s Ł₃; what holds and what fails; Kleene logic has no tautologies; monotonicity in the order of information |
| [`ManyValuedLogic.FixedPoint`](ManyValuedLogic/FixedPoint.lean) | least fixed points of monotone maps; Kripke’s jump for sentences that speak about truth; the liar and the truth teller |
| [`ManyValuedLogic.Lukasiewicz`](ManyValuedLogic/Lukasiewicz.lean) | Łukasiewicz logic with `n + 1` truth values: axioms, deduction theorem, contraction, Lindenbaum’s theorem on divisors; the logic with rational truth values |
| [`ManyValuedLogic.Intuitionistic`](ManyValuedLogic/Intuitionistic.lean) | a Hilbert system for intuitionistic logic, sound for Heyting algebras; no finite matrix has exactly its theorems; infinitely many logics between it and classical logic (Gödel 1932) |

Truth tables run inside Lean: for finitely many truth values and atoms, `by decide` settles whether a formula is a tautology and whether it follows from finitely many premises. The tests use this to check a table of classical laws against five logics.

For example:

```lean
theorem Intuitionistic.not_exists_finite_matrix {V : Type v} [Finite V] (M : LogicalMatrix V) :
    ¬ ∀ φ : Formula ℕ, M.Tautology φ ↔ Intuitionistic ∅ φ
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "ManyValuedLogic"
git = "https://github.com/moenarch-research/many-valued-logic"
rev = "v0.1.0"
```

Then `import ManyValuedLogic`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

The language is propositional and has the fixed connectives negation, conjunction, disjunction and implication. Matrices for other signatures are not covered.

Intuitionistic logic is the only logic here with a proof calculus, and only its soundness is proved. There are no axiomatisations of the Kleene and Łukasiewicz logics with completeness proofs. Łukasiewicz logic with real truth values is not covered. The library has the rational ones.

Kripke’s construction is done for named sentences without quantifiers. The least fixed point is obtained by Zorn’s lemma and not as the limit of the ordinal stages.

## Related work

* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, has a calculus for Łukasiewicz logic with values in the interval from 0 to 1, with a completeness theorem and a decision procedure, and a complete natural deduction system for weak Kleene logic. This library has no calculi for these logics. It compares the finite Łukasiewicz logics with each other.
* [linglib](https://github.com/linglib-community/linglib), a library for linguistics, treats three truth values in depth: the strong, middle and weak Kleene tables, monotonicity in the order of information, supervaluations, quantifiers, and the logics K₃ and LP, also mixed with each other. It has no matrices with more truth values.
* [MV-Logics-and-Finitesatz](https://github.com/Danelnov/MV-Logics-and-Finitesatz) defines logical matrices over arbitrary signatures and translates consequence in finite matrices into a question about polynomials.
* [cslib-frontier](https://github.com/cslib-community/cslib-frontier) has a logic with any number of indeterminate truth values. It proves that it is decidable and, if the indeterminate values are infinitely many, has no finite matrix.
* [lukasiewicz-many-valued-logic-lean](https://github.com/alexeyev/lukasiewicz-many-valued-logic-lean) and [MV-Algebras](https://github.com/MassimoMarruso/MV-Algebras) are about MV-algebras, the algebras of Łukasiewicz logic. This library has no MV-algebras.
* [Foundation](https://github.com/FormalizedFormalLogic/Foundation) and [CSLib](https://github.com/leanprover/cslib) prove that intuitionistic logic is complete for Heyting algebras. Here only soundness is proved, and it is used for Gödel’s theorems on finite matrices.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## Origin

Written for moenarch-research.

## References

* D. A. Bochvar, *On a three-valued logical calculus and its application to the analysis of the paradoxes of the classical extended functional calculus* (1938; English translation 1981)
* K. Gödel, *Zum intuitionistischen Aussagenkalkül* (1932)
* S. Gottwald, *A Treatise on Many-Valued Logics* (2001)
* S. C. Kleene, *Introduction to Metamathematics* (1952)
* S. Kripke, *Outline of a Theory of Truth*, The Journal of Philosophy 72 (1975)
* J. Łukasiewicz, *O logice trójwartościowej* (1920)
* J. Łukasiewicz and A. Tarski, *Untersuchungen über den Aussagenkalkül* (1930)
* G. Malinowski, *Many-Valued Logics* (1993)
* A. Tarski, *Fundamentale Begriffe der Methodologie der deduktiven Wissenschaften I* (1930)

## Licence

[Apache 2.0](LICENSE)

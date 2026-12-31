/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import ManyValuedLogic

/-!
# The patient who is on neither list

A hospital keeps a database of allergies. Ada is allergic to penicillin, Ben is not, and for Cem the
field is empty. Somebody asks for the list of all patients who are allergic to penicillin: Ada.
Somebody else asks for all who are *not* allergic: Ben. Whoever has only the second list does not
see that a patient is missing. And if one asks for all patients who are allergic or not allergic,
Cem is missing again.

Databases that use the language SQL answer in this way. They calculate with three truth values:
true, false and unknown. A patient is on the list if the answer is *true*. **Many-valued logic**
studies such calculations. Which laws of ordinary logic are left if there are more values than true
and false?
-/

namespace ManyValuedLogicTest.Tour

open ManyValuedLogic LogicalMatrix Three

/-!
# Calculating with “unknown”

The three values are written `t`, `f` and `u`. The rule is: say “unknown” only if the answer really
depends on what is not known. “False and unknown” is false, whatever the unknown part may be. “True
or unknown” is true. “True and unknown” is unknown. These are the tables of Stephen Kleene, called
`strongKleene` here:

| `p` | `q` | `p` and `q` | `p` or `q` | not `p` |
| --- | --- | --- | --- | --- |
| `t` | `u` | `u` | `t` | `f` |
| `f` | `u` | `f` | `u` | `t` |
| `u` | `u` | `u` | `u` | `u` |

In formulas `⋏` is “and”, `⋎` is “or”, `∼` is “not” and `⇒` is “if … then”.
-/

inductive Drug | penicillin | aspirin

/-- What the database knows about the allergies of each patient. -/
def ada : Drug → Three | .penicillin => t | .aspirin => f

def ben : Drug → Three | .penicillin => f | .aspirin => f

def cem : Drug → Three | .penicillin => u | .aspirin => t

/-- The answer to a question: the patients for whom it has the value `t`. -/
def patientsWith (question : Formula Drug) : List String :=
  [("Ada", ada), ("Ben", ben), ("Cem", cem)].filterMap fun (name, entry) =>
    if strongKleene.eval entry question = t then some name else none

abbrev penicillin : Formula Drug := .atom .penicillin

abbrev aspirin : Formula Drug := .atom .aspirin

/-- info: ["Ben"] -/
#guard_msgs in
#eval patientsWith (∼penicillin)

/-- info: ["Ada", "Ben"] -/
#guard_msgs in
#eval patientsWith (penicillin ⋎ ∼penicillin)

/-- Cem is allergic to aspirin, so the missing entry does no harm here. -/
example : strongKleene.eval cem (penicillin ⋎ aspirin) = t := rfl

/-- There is another set of tables, the weak ones. In them one unknown part makes everything
unknown, like an error in one cell of a spreadsheet. -/
example : weakKleene.eval cem (penicillin ⋎ aspirin) = u := rfl

/-!
# No sentence is always true, but conclusions remain

“Allergic or not allergic” is not always true any more. Is any formula? No. If all atoms are
unknown, every formula is unknown.
-/

example {Atom : Type} (φ : Formula Atom) : ¬ strongKleene.Tautology φ :=
  not_tautology_strongKleene φ

/-!
Still, one can draw conclusions. A formula **follows** from premises if it is true whenever all
premises are true. From `φ` and `φ ⇒ ψ` follows `ψ`, as usual. From `φ` follows `φ`, but “if `φ`
then `φ`” is not a law. So one cannot put every conclusion into an “if … then” sentence.
-/

example {Atom : Type} (φ ψ : Formula Atom) : strongKleene.Entails {φ, φ ⇒ ψ} ψ :=
  strongKleene_modusPonens φ ψ

/-- Ordinary logic comes back if one adds “`a` or not `a`” as a premise for each atom `a`. -/
example {Atom : Type} {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    LogicalMatrix.classical.Entails Γ φ ↔
      strongKleene.Entails (Γ ∪ Set.range fun a => .atom a ⋎ ∼(.atom a)) φ :=
  classical_entails_iff_strongKleene

/-!
# New facts do not overturn old answers

One day Cem is tested, and the empty field is filled. Do we have to check all former answers? Only
those that were “unknown”. What was true stays true, and what was false stays false.

```figure
f (0,0) "f" "false"
t (2,0) "t" "true"
u (1,1) "u" "unknown"
u -> f
u -> t
caption: The order of information. Learning something means going up. From `f` or `t` no way leads
further.
```

The theorem behind this says that the value of every formula is monotone in this order.
-/

example {Atom : Type} (φ : Formula Atom) :
    Monotone fun v : Atom → Three => strongKleene.eval v φ :=
  monotone_eval_strongKleene φ

/-!
# More values do not always mean fewer laws

Jan Łukasiewicz wanted to keep “if `p` then `p`” as a law, even if `p` is a sentence about the open
future. So he let “unknown implies unknown” be true. The price is the theorem of the last section:
an implication that is true today can be false tomorrow (`not_monotone_lukasiewiczThree`).

His idea also works with more values. `lukasiewicz n` has the `n + 1` values `0, 1/n, 2/n, …, 1`,
written as `0, 1, …, n`. Do the laws get fewer when there are more values? Not always. The laws for
`n` are laws for `m` exactly if `m` divides `n`.

```figure
a (0.84,2) "2 values" "n = 1" .accent
b (0.00,1) "3 values" "n = 2"
c (1.68,1) "4 values" "n = 3"
d (-0.50,0) "5 values" "n = 4"
e (0.84,0) "7 values" "n = 6"
b -> a
c -> a
d -> b
e -> b
e -> c
caption: An arrow means: every law of the upper logic is a law of the lower one. With two values
this is classical logic.
```
-/

example {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ φ : Formula Unit, (lukasiewicz n).Tautology φ → (lukasiewicz m).Tautology φ) ↔
      m ∣ n :=
  lukasiewicz_forall_tautology_imp_iff hm hn

/-- So some formula is always true with four values, but not with three. -/
example : ∃ φ : Formula Unit,
    (lukasiewicz 3).Tautology φ ∧ ¬ (lukasiewicz 2).Tautology φ := by
  have := (lukasiewicz_forall_tautology_imp_iff (m := 2) (n := 3) (by decide)
    (by decide)).not.mpr (by decide)
  simpa using this

/-!
# The liar gets no value

“This sentence is not true.” If it is true, it is not true. If it is false, it is true. Saul Kripke
proposed to leave such sentences without a value. In a `SentenceSystem` sentences have names, and
they can say of each other that they are true. An assignment of values is acceptable if each
sentence `s` has the same value as the claim that `s` is true.

Such assignments always exist, and there is a least one, which gives a value only where it has to.
The reason is the theorem about new facts above. The liar has the value `u` in each of them.
-/

example {Base Name : Type} (S : SentenceSystem Base Name) (w : Base → Three)
    {liar : Name} (hs : S.sentence liar = ∼(.atom (.inr liar)))
    {v : Name → Three} (hv : v ∈ Function.fixedPoints (S.jump w)) : v liar = u :=
  S.eq_u_of_liar w hs hv

/-!
The sentence “This sentence is true” is different. It has no value in the least assignment
(`SentenceSystem.leastFixedPoint_truthTeller`). But one may also call it true or false, and no
contradiction arises.

# A logic that no finite table describes

Can every logic be given by a truth table, if one takes enough values? Kurt Gödel showed in 1932
that this is not so. **Intuitionistic logic** is the logic of constructive proofs. It does not
accept “`p` or not `p`” as a law. No table with finitely many values has exactly its laws.
-/

example {V : Type} [Finite V] (M : LogicalMatrix V) :
    ¬ ∀ φ : Formula ℕ, M.Tautology φ ↔ Intuitionistic ∅ φ :=
  Intuitionistic.not_exists_finite_matrix M

/-!
The proof uses a formula that says: among `n + 1` sentences two are equivalent. With at most `n`
truth values two of the sentences must have the same value. So every table with at most `n` values
that respects the intuitionistic laws makes this formula a law. But it is not an intuitionistic
one.
-/

end ManyValuedLogicTest.Tour

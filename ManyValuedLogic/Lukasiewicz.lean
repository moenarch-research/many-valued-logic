/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import ManyValuedLogic.Kleene
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Finitely valued Łukasiewicz logic

`lukasiewicz n` has the `n + 1` truth values `0, 1, …, n`. The number `k` stands for the degree
`k / n`, and only the greatest value is designated. In the usual notation this is the logic
Ł with index `n + 1`. The operations are

* `¬x = n - x`,
* `x ∧ y = min x y` and `x ∨ y = max x y`,
* `x ⇒ y = min n (n - x + y)`.

`lukasiewiczRat` has all rational numbers from 0 to 1 as truth values. See J. Łukasiewicz and
A. Tarski, *Untersuchungen über den Aussagenkalkül* (1930).

The case `n = 0` has one truth value, which is designated. It is allowed but trivial.

## Main results

* `lukasiewicz_axiom₁` to `lukasiewicz_axiom₄`: Łukasiewicz's axioms are tautologies for each `n`.
* `lukasiewicz_excludedMiddle_iff`: excluded middle is a tautology iff `n ≤ 1`.
* `lukasiewicz_entails_insert_iff`: the deduction theorem of Ł with index `n + 1`, in which the
  antecedent is used `n` times.
* `lukasiewicz_contraction_iff`: `n + 1` copies of an antecedent can be contracted to `n` copies,
  but not `n` copies to `n - 1`. So no two of these logics have the same tautologies:
  `lukasiewicz_tautology_iff_iff`.
* `lukasiewicz_forall_tautology_imp_iff`: Lindenbaum's theorem. For positive `m` and `n`, the
  tautologies for `n` are tautologies for `m` iff `m` divides `n`.
* `lukasiewiczRat_tautology_iff`: the tautologies of the logic with rational truth values are the
  common tautologies of the finitely valued logics.
-/

@[expose] public section

namespace ManyValuedLogic

universe u

/-- Łukasiewicz logic with the `n + 1` truth values `0, …, n`, of which `n` is designated. -/
def lukasiewicz (n : ℕ) : LogicalMatrix (Fin (n + 1)) where
  neg := Fin.rev
  conj := min
  disj := max
  imp x y := ⟨min n (n - x + y), by omega⟩
  designated := {Fin.last n}

instance (n : ℕ) : DecidablePred (· ∈ (lukasiewicz n).designated) :=
  inferInstanceAs (DecidablePred (· = Fin.last n))

variable {Atom : Type u} {n : ℕ}

section Values

variable (v : Atom → Fin (n + 1)) (φ ψ : Formula Atom)

/-- The value of a negation is `n` minus the value of the formula. -/
theorem lukasiewicz_val_neg :
    ((lukasiewicz n).eval v (∼φ) : ℕ) = n - (lukasiewicz n).eval v φ := by
  simp only [LogicalMatrix.eval, lukasiewicz, Fin.val_rev]; omega

/-- The value of a conjunction is the minimum. -/
theorem lukasiewicz_val_conj : ((lukasiewicz n).eval v (φ ⋏ ψ) : ℕ) =
    min ((lukasiewicz n).eval v φ : ℕ) ((lukasiewicz n).eval v ψ) :=
  Fin.val_min _ _

/-- The value of a disjunction is the maximum. -/
theorem lukasiewicz_val_disj : ((lukasiewicz n).eval v (φ ⋎ ψ) : ℕ) =
    max ((lukasiewicz n).eval v φ : ℕ) ((lukasiewicz n).eval v ψ) :=
  Fin.val_max _ _

/-- The value of an implication `x ⇒ y` is `n - x + y`, but at most `n`. -/
theorem lukasiewicz_val_imp : ((lukasiewicz n).eval v (φ ⇒ ψ) : ℕ) =
    min n (n - (lukasiewicz n).eval v φ + (lukasiewicz n).eval v ψ) := rfl

theorem mem_designated_lukasiewicz {x : Fin (n + 1)} :
    x ∈ (lukasiewicz n).designated ↔ (x : ℕ) = n :=
  Fin.ext_iff

/-- An implication is designated iff the value does not decrease. -/
theorem lukasiewicz_imp_designated_iff : (lukasiewicz n).eval v (φ ⇒ ψ) ∈
    (lukasiewicz n).designated ↔ (lukasiewicz n).eval v φ ≤ (lukasiewicz n).eval v ψ := by
  rw [mem_designated_lukasiewicz, lukasiewicz_val_imp, Fin.le_def]; omega

end Values

/-! ### Tautologies -/

section Tautologies

variable (n) (φ ψ χ : Formula Atom)

/-- Łukasiewicz's first axiom, weakening. -/
theorem lukasiewicz_axiom₁ : (lukasiewicz n).Tautology (φ ⇒ ψ ⇒ φ) := fun v => by
  simp only [mem_designated_lukasiewicz, lukasiewicz_val_imp]; omega

/-- Łukasiewicz's second axiom, transitivity of implication. -/
theorem lukasiewicz_axiom₂ :
    (lukasiewicz n).Tautology ((φ ⇒ ψ) ⇒ (ψ ⇒ χ) ⇒ (φ ⇒ χ)) := fun v => by
  simp only [mem_designated_lukasiewicz, lukasiewicz_val_imp]; omega

/-- Łukasiewicz's third axiom. It says that `(φ ⇒ ψ) ⇒ ψ` is symmetric in `φ` and `ψ`. -/
theorem lukasiewicz_axiom₃ :
    (lukasiewicz n).Tautology (((φ ⇒ ψ) ⇒ ψ) ⇒ ((ψ ⇒ φ) ⇒ φ)) := fun v => by
  simp only [mem_designated_lukasiewicz, lukasiewicz_val_imp]; omega

/-- Łukasiewicz's fourth axiom, contraposition. -/
theorem lukasiewicz_axiom₄ :
    (lukasiewicz n).Tautology ((∼φ ⇒ ∼ψ) ⇒ (ψ ⇒ φ)) := fun v => by
  simp only [mem_designated_lukasiewicz, lukasiewicz_val_imp, lukasiewicz_val_neg]; omega

/-- Disjunction is definable from implication: `φ ∨ ψ` has the value of `(φ ⇒ ψ) ⇒ ψ`. -/
theorem lukasiewicz_eval_disj (v : Atom → Fin (n + 1)) :
    (lukasiewicz n).eval v (φ ⋎ ψ) = (lukasiewicz n).eval v ((φ ⇒ ψ) ⇒ ψ) := by
  ext; simp only [lukasiewicz_val_imp, lukasiewicz_val_disj]; omega

/-- Conjunction is definable from negation and disjunction. -/
theorem lukasiewicz_eval_conj (v : Atom → Fin (n + 1)) :
    (lukasiewicz n).eval v (φ ⋏ ψ) = (lukasiewicz n).eval v (∼(∼φ ⋎ ∼ψ)) := by
  ext; simp only [lukasiewicz_val_neg, lukasiewicz_val_disj, lukasiewicz_val_conj]; omega

/-- Modus ponens is valid. -/
theorem lukasiewicz_modusPonens : (lukasiewicz n).Entails {φ, φ ⇒ ψ} ψ := fun v hv => by
  have h₁ := hv φ (by simp)
  have h₂ := hv (φ ⇒ ψ) (by simp)
  simp only [mem_designated_lukasiewicz, lukasiewicz_val_imp] at *; omega

/-- Excluded middle for an atom is a tautology only with at most two truth values. -/
theorem lukasiewicz_excludedMiddle_iff (a : Atom) :
    (lukasiewicz n).Tautology (.atom a ⋎ ∼(.atom a)) ↔ n ≤ 1 := by
  simp only [LogicalMatrix.Tautology, mem_designated_lukasiewicz, lukasiewicz_val_disj,
    lukasiewicz_val_neg]
  refine ⟨fun h => ?_, fun h v => by omega⟩
  by_contra! hn
  have := h fun _ => ⟨1, by omega⟩
  simp only [LogicalMatrix.eval] at this
  omega

end Tautologies

/-! ### Repeated antecedents -/

/-- `impPow k φ ψ` is `φ ⇒ (φ ⇒ … ⇒ (φ ⇒ ψ))` with `k` copies of `φ`. -/
def Formula.impPow (k : ℕ) (φ ψ : Formula Atom) : Formula Atom := (φ ⇒ ·)^[k] ψ

@[simp] theorem Formula.impPow_zero (φ ψ : Formula Atom) : impPow 0 φ ψ = ψ := rfl

theorem Formula.impPow_succ (k : ℕ) (φ ψ : Formula Atom) :
    impPow (k + 1) φ ψ = (φ ⇒ impPow k φ ψ) :=
  Function.iterate_succ_apply' ..

open Formula

/-- The value of an implication with `k` copies of the antecedent is `k * (n - x) + y`, but at most
`n`. -/
theorem lukasiewicz_val_impPow (v : Atom → Fin (n + 1)) (φ ψ : Formula Atom) (k : ℕ) :
    ((lukasiewicz n).eval v (impPow k φ ψ) : ℕ) =
      min n (k * (n - (lukasiewicz n).eval v φ) + (lukasiewicz n).eval v ψ) := by
  induction k with
  | zero => simp only [impPow_zero]; omega
  | succ k ih => rw [impPow_succ, lukasiewicz_val_imp, ih, Nat.succ_mul]; omega

/-- The deduction theorem for `n + 1` truth values: `ψ` follows from `Γ` and `φ` iff
`φ ⇒ (φ ⇒ … ⇒ (φ ⇒ ψ))` with `n` copies of `φ` follows from `Γ`. -/
theorem lukasiewicz_entails_insert_iff {Γ : Set (Formula Atom)} {φ ψ : Formula Atom} :
    (lukasiewicz n).Entails (insert φ Γ) ψ ↔ (lukasiewicz n).Entails Γ (impPow n φ ψ) := by
  simp only [LogicalMatrix.Entails, Set.forall_mem_insert, mem_designated_lukasiewicz,
    lukasiewicz_val_impPow]
  refine forall_congr' fun v => ⟨fun h hΓ => ?_, fun h ⟨hφ, hΓ⟩ => ?_⟩
  · by_cases hφ : ((lukasiewicz n).eval v φ : ℕ) = n
    · rw [h ⟨hφ, hΓ⟩]; omega
    · have := Nat.le_mul_of_pos_right n (show 0 < n - (lukasiewicz n).eval v φ by omega)
      omega
  · have := h hΓ
    rw [hφ, Nat.sub_self, Nat.mul_zero] at this
    omega

/-- With `n + 1` truth values, `k + 1` copies of an antecedent can be contracted to `k` copies iff
`n ≤ k`. For `k = 1` this is the usual law of contraction, which fails from three values on. -/
theorem lukasiewicz_contraction_iff {a b : Atom} (hab : a ≠ b) (k : ℕ) :
    (lukasiewicz n).Tautology
      (impPow (k + 1) (.atom a) (.atom b) ⇒ impPow k (.atom a) (.atom b)) ↔ n ≤ k := by
  classical
  simp only [LogicalMatrix.Tautology, lukasiewicz_imp_designated_iff, Fin.le_def,
    lukasiewicz_val_impPow]
  constructor
  · intro h
    by_contra! hk
    have := h fun c => if c = a then ⟨n - 1, by omega⟩ else 0
    have h₁ : n - (n - 1) = 1 := by omega
    simp only [LogicalMatrix.eval, ite_true, hab.symm, ite_false, Fin.val_zero, h₁] at this
    omega
  · intro hk v
    by_cases ha : ((lukasiewicz n).eval v (.atom a) : ℕ) = n
    · simp [ha]
    · have := Nat.le_mul_of_pos_right k
        (show 0 < n - (lukasiewicz n).eval v (.atom a) by omega)
      omega

/-- Logics with different finite numbers of truth values have different tautologies. -/
theorem lukasiewicz_tautology_iff_iff {m : ℕ} :
    (∀ φ : Formula Bool, (lukasiewicz m).Tautology φ ↔ (lukasiewicz n).Tautology φ) ↔ m = n := by
  refine ⟨fun h => ?_, by rintro rfl _; rfl⟩
  have key (k : ℕ) := h (impPow (k + 1) (.atom true) (.atom false) ⇒
    impPow k (.atom true) (.atom false))
  simp only [lukasiewicz_contraction_iff (show true ≠ false by decide)] at key
  exact le_antisymm ((key n).mpr le_rfl) ((key m).mp le_rfl)

/-! ### Comparisons between numbers of truth values -/

/-- Two-valued Łukasiewicz logic is classical logic. -/
def lukasiewiczOneHom : LogicalMatrix.StrictHom .classical (lukasiewicz 1) where
  toFun b := if b then 1 else 0
  map_neg := by decide
  map_conj := by decide
  map_disj := by decide
  map_imp := by decide
  mem_designated := by decide

/-- Łukasiewicz logic with two values is classical logic. -/
theorem lukasiewicz_one_entails_iff {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    (lukasiewicz 1).Entails Γ φ ↔ LogicalMatrix.classical.Entails Γ φ :=
  (lukasiewiczOneHom.entails_iff (by decide)).symm

/-- The three-valued tables agree with the general definition, with `f`, `u`, `t` as 0, 1, 2. -/
def lukasiewiczThreeHom : LogicalMatrix.StrictHom lukasiewiczThree (lukasiewicz 2) where
  toFun
    | .f => 0
    | .u => 1
    | .t => 2
  map_neg := by decide
  map_conj := by decide
  map_disj := by decide
  map_imp := by decide
  mem_designated := by decide

/-- Łukasiewicz logic with the values `0`, `1`, `2` is his three-valued logic. -/
theorem lukasiewicz_two_entails_iff {Γ : Set (Formula Atom)} {φ : Formula Atom} :
    (lukasiewicz 2).Entails Γ φ ↔ lukasiewiczThree.Entails Γ φ :=
  (lukasiewiczThreeHom.entails_iff (by decide)).symm

/-- For `n = m * k` with `k` positive, multiplication by `k` embeds the logic of `m` into the logic
of `n`. -/
def lukasiewiczMulHom (m k : ℕ) (hk : 0 < k) :
    LogicalMatrix.StrictHom (lukasiewicz m) (lukasiewicz (m * k)) where
  toFun x := ⟨x * k, Nat.lt_succ_of_le (Nat.mul_le_mul_right k (by omega))⟩
  map_neg x := by
    ext; simp only [lukasiewicz, Fin.val_rev, Nat.add_sub_add_right, Nat.sub_mul]
  map_conj x y := by
    ext; simp only [lukasiewicz, Fin.val_min]; exact min_mul_of_nonneg _ _ (Nat.zero_le k)
  map_disj x y := by
    ext; simp only [lukasiewicz, Fin.val_max]; exact max_mul_of_nonneg _ _ (Nat.zero_le k)
  map_imp x y := by
    ext; simp only [lukasiewicz, ← Nat.sub_mul, ← Nat.add_mul]
    exact min_mul_of_nonneg _ _ (Nat.zero_le k)
  mem_designated x := by
    simp only [mem_designated_lukasiewicz]
    exact ⟨Nat.eq_of_mul_eq_mul_right hk, fun h => by rw [h]⟩

/-- If `m` divides a positive number `n`, then consequence for `n` implies consequence for `m`. -/
theorem lukasiewicz_entails_of_dvd {m : ℕ} (hn : 0 < n) (hd : m ∣ n) {Γ : Set (Formula Atom)}
    {φ : Formula Atom} (h : (lukasiewicz n).Entails Γ φ) : (lukasiewicz m).Entails Γ φ := by
  obtain ⟨k, rfl⟩ := hd
  exact (lukasiewiczMulHom m k (Nat.pos_of_mul_pos_left hn)).entails h

/-- If `m` divides `n`, then the tautologies for `n` are tautologies for `m`. -/
theorem lukasiewicz_tautology_of_dvd {m : ℕ} (hn : 0 < n) (hd : m ∣ n) {φ : Formula Atom}
    (h : (lukasiewicz n).Tautology φ) : (lukasiewicz m).Tautology φ :=
  (LogicalMatrix.entails_empty_iff _).mp
    (lukasiewicz_entails_of_dvd hn hd ((LogicalMatrix.entails_empty_iff _).mpr h))

/-- A theorem that Łukasiewicz and Tarski credit to Lindenbaum: every tautology with `n + 1` truth
values is a tautology with `m + 1` truth values iff `m` divides `n`. One atom is enough for this. -/
theorem lukasiewicz_forall_tautology_imp_iff {m : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (∀ φ : Formula Unit, (lukasiewicz n).Tautology φ → (lukasiewicz m).Tautology φ) ↔ m ∣ n := by
  refine ⟨fun h => ?_, fun hd _ => lukasiewicz_tautology_of_dvd hn hd⟩
  -- `χ` says of the atom `p` that `¬p` is `(m - 1) p`, which holds for the degree `1 / m` only.
  let p : Formula Unit := .atom ()
  let bot : Formula Unit := ∼(p ⇒ p)
  let χ : Formula Unit := equiv (∼p) (impPow (m - 1) (∼p) bot)
  have val (k : ℕ) (v : Unit → Fin (k + 1)) :
      (((lukasiewicz k).eval v χ : ℕ) = k ↔ k - v () = min k ((m - 1) * v ())) ∧
        ((lukasiewicz k).eval v (impPow n χ bot) : ℕ) =
          min k (n * (k - (lukasiewicz k).eval v χ)) := by
    have hp : ((lukasiewicz k).eval v p : ℕ) = v () := rfl
    have hbot : ((lukasiewicz k).eval v bot : ℕ) = 0 := by
      rw [lukasiewicz_val_neg, lukasiewicz_val_imp]; omega
    have hv : k - (k - (v () : ℕ)) = v () := by omega
    refine ⟨?_, by rw [lukasiewicz_val_impPow, hbot, Nat.add_zero]⟩
    simp only [χ, equiv, lukasiewicz_val_conj, lukasiewicz_val_imp, lukasiewicz_val_impPow,
      lukasiewicz_val_neg, hp, hbot, hv]
    omega
  by_contra hd
  have hval := h (impPow n χ bot) fun v => by
    rw [mem_designated_lukasiewicz, (val n v).2]
    have hχ : ((lukasiewicz n).eval v χ : ℕ) ≠ n := fun hχ => hd ⟨v (), by
      have h₁ := (val n v).1.mp hχ
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
      simp only [Nat.zero_add, Nat.add_sub_cancel, Nat.add_mul] at *
      rcases Nat.eq_zero_or_pos (v () : ℕ) with h₀ | h₀
      · rw [h₀] at h₁; omega
      · omega⟩
    have := Nat.le_mul_of_pos_right n (show 0 < n - (lukasiewicz n).eval v χ by omega)
    omega
  have h₁ := hval fun _ => ⟨1, by omega⟩
  rw [mem_designated_lukasiewicz, (val m _).2, (val m _).1.mpr (by simp only []; omega),
    Nat.sub_self, Nat.mul_zero] at h₁
  omega

/-- Every tautology of a finitely valued Łukasiewicz logic with at least two values is classical. -/
theorem classical_tautology_of_lukasiewicz (hn : 0 < n) {φ : Formula Atom}
    (h : (lukasiewicz n).Tautology φ) : LogicalMatrix.classical.Tautology φ :=
  lukasiewiczOneHom.tautology (lukasiewicz_tautology_of_dvd hn (one_dvd n) h)

/-! ### Rational truth values -/

/-- Łukasiewicz logic with all rational numbers from 0 to 1 as truth values. -/
def lukasiewiczRat : LogicalMatrix (Set.Icc (0 : ℚ) 1) where
  neg x := ⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩
  conj x y := ⟨min x y, le_min x.2.1 y.2.1, (min_le_left _ _).trans x.2.2⟩
  disj x y := ⟨max x y, x.2.1.trans (le_max_left _ _), max_le x.2.2 y.2.2⟩
  imp x y := ⟨min 1 (1 - x + y),
    le_min zero_le_one (by linarith [x.2.2, y.2.1]), min_le_left _ _⟩
  designated := {x | (x : ℚ) = 1}

/-- The truth value `k` of `lukasiewicz n` stands for the degree `k / n`. -/
def lukasiewiczRatHom (hn : 0 < n) :
    LogicalMatrix.StrictHom (lukasiewicz n) lukasiewiczRat where
  toFun x := ⟨(x : ℕ) / n, by positivity, by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast Nat.le_of_lt_succ x.2⟩
  map_neg x := by
    ext
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hx : (x : ℕ) ≤ n := Nat.le_of_lt_succ x.2
    simp only [lukasiewicz, lukasiewiczRat, Fin.val_rev, Nat.add_sub_add_right, Nat.cast_sub hx]
    field_simp
  map_conj x y := by
    ext
    simp only [lukasiewicz, lukasiewiczRat, Fin.val_min, Nat.cast_min]
    exact (min_div_div_right (Nat.cast_nonneg (α := ℚ) n) _ _).symm
  map_disj x y := by
    ext
    simp only [lukasiewicz, lukasiewiczRat, Fin.val_max, Nat.cast_max]
    exact (max_div_div_right (Nat.cast_nonneg (α := ℚ) n) _ _).symm
  map_imp x y := by
    ext
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hx : (x : ℕ) ≤ n := Nat.le_of_lt_succ x.2
    simp only [lukasiewicz, lukasiewiczRat, Nat.cast_min, Nat.cast_add, Nat.cast_sub hx]
    rw [← min_div_div_right (Nat.cast_nonneg (α := ℚ) n), div_self hn', add_div, sub_div,
      div_self hn']
  mem_designated x := by
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mem_designated_lukasiewicz]
    change ((x : ℕ) : ℚ) / n = 1 ↔ _
    rw [div_eq_one_iff_eq hn', Nat.cast_inj]

/-- The tautologies for rational truth values are the common tautologies of all finite numbers of
truth values. -/
theorem lukasiewiczRat_tautology_iff {φ : Formula Atom} :
    lukasiewiczRat.Tautology φ ↔ ∀ n, (lukasiewicz n).Tautology φ := by
  classical
  constructor
  · intro h n
    rcases n.eq_zero_or_pos with rfl | hn
    · exact fun v => Subsingleton.elim (α := Fin 1) _ _
    · exact (lukasiewiczRatHom hn).tautology h
  · intro h v
    -- A common denominator of the finitely many values that matter.
    let N : ℕ := ∏ a ∈ φ.finite_atoms.toFinset, (v a : ℚ).den
    have hN : 0 < N := Finset.prod_pos fun a _ => (v a : ℚ).den_pos
    have key : ∀ a ∈ φ.atoms, ∃ k : Fin (N + 1), (lukasiewiczRatHom hN).toFun k = v a := by
      intro a ha
      obtain ⟨c, hc⟩ : (v a : ℚ).den ∣ N :=
        Finset.dvd_prod_of_mem (fun a => (v a : ℚ).den) (φ.finite_atoms.mem_toFinset.mpr ha)
      have hnum : 0 ≤ (v a : ℚ).num := Rat.num_nonneg.mpr (v a).2.1
      have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
      have hval : ((((v a : ℚ).num.toNat * c : ℕ) : ℚ)) / N = v a := by
        have h₁ : (((v a : ℚ).num.toNat : ℕ) : ℚ) = (v a : ℚ).num := by
          exact_mod_cast Int.toNat_of_nonneg hnum
        have h₂ : (N : ℚ) = (v a : ℚ).den * c := by exact_mod_cast hc
        have hc' : (c : ℚ) ≠ 0 := by rintro h; simp [h₂, h] at hN'
        rw [Nat.cast_mul, h₁, h₂, mul_div_mul_right _ _ hc', Rat.num_div_den]
      have hle : (v a : ℚ).num.toNat * c < N + 1 := by
        have h₁ := (v a).2.2
        rw [← hval, div_le_one (by positivity)] at h₁
        exact Nat.lt_succ_of_le (by exact_mod_cast h₁)
      exact ⟨⟨_, hle⟩, Subtype.ext hval⟩
    let w : Atom → Fin (N + 1) := fun a => if ha : a ∈ φ.atoms then (key a ha).choose else 0
    have hw : ∀ a ∈ φ.atoms, v a = (lukasiewiczRatHom hN).toFun (w a) := fun a ha => by
      simp only [w, dite_eq_left ha]; exact (key a ha).choose_spec.symm
    rw [lukasiewiczRat.eval_congr hw, ← (lukasiewiczRatHom hN).map_eval,
      (lukasiewiczRatHom hN).mem_designated]
    exact h N w

end ManyValuedLogic

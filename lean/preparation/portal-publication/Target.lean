import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.FieldTheory.RatFunc.Basic

open scoped BigOperators
open Classical

/-- A standard-module link state, with defects represented by fixed points.
The paired sites are noncrossing and no arc encloses a defect. -/
abbrev PRTransfer.LinkState (n : ℕ) :=
  {p : Fin n → Fin n //
    Function.Involutive p ∧
    (∀ a b, a < b → b < p a → p a < p b → False) ∧
    (∀ a b, a < b → b < p a → p b ≠ b)}

noncomputable instance (n : ℕ) : Fintype (PRTransfer.LinkState n) := Fintype.ofFinite _

abbrev PRTransfer.Operator (R : Type*) (n : ℕ) :=
  Matrix (PRTransfer.LinkState n) (PRTransfer.LinkState n) R

def PRTransfer.reconnect {n : ℕ} (a b : Fin n) (p : Fin n → Fin n) (i : Fin n) : Fin n :=
  if i = a then b
  else if i = b then a
  else if p i = a then if p b = b then i else p b
  else if p i = b then if p a = a then i else p a
  else p i

/-- The adjacent cup-cap generator on the direct sum of all standard modules.
The index is zero-based. Closing a loop weighs β and joining two defects acts by zero. -/
noncomputable def PRTransfer.generator {R : Type*} [CommRing R] (n : ℕ) (β : R) (i : ℕ) :
    PRTransfer.Operator R n :=
  fun x y =>
    if bound : i + 1 < n then
      let a : Fin n := ⟨i, Nat.lt_trans (Nat.lt_succ_self i) bound⟩
      let b : Fin n := ⟨i + 1, bound⟩
      let p := y.val
      if p a = b then
        if x = y then β else 0
      else if p a = a ∧ p b = b then 0
      else if x.val = PRTransfer.reconnect a b p then 1 else 0
    else 0

/-- The interval tangle (4.41) on `w + 2` sites starting at site `j` (zero-based).
An additional site on the right adds the corresponding R-operator on each side. -/
noncomputable def PRTransfer.interval {R : Type*} [CommRing R] (n : ℕ) (β u : R) (j : ℕ) :
    ℕ → PRTransfer.Operator R n
  | 0 => PRTransfer.generator n β j
  | w + 1 =>
    let r := 1 + u • PRTransfer.generator n β (j + w + 1)
    r * PRTransfer.interval n β u j w * r

/-- The double sum in (4.45) and (4.74). -/
noncomputable def PRTransfer.residual {R : Type*} [CommRing R] (n : ℕ) (β u : R) :
    PRTransfer.Operator R n :=
  ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
    u ^ (2 * k) • PRTransfer.interval n β u j (n - (j + k + 2))

noncomputable def PRTransfer.scalarTerm {R : Type*} [CommRing R] (n : ℕ) (β u : R) : R :=
  β * (∑ j ∈ Finset.range (n + 1), (u ^ 2) ^ j) +
    2 * u * (∑ j ∈ Finset.range n, (u ^ 2) ^ j)

def PRTransfer.spectralFactor {R : Type*} [CommRing R] (β u : R) : R :=
  u * (β + 2 * u) * (2 + β * u)

/-- The standard-module image of the transfer operator by Proposition 4.4. -/
noncomputable def PRTransfer.transfer {R : Type*} [CommRing R] (n : ℕ) (β u : R) :
    PRTransfer.Operator R n :=
  PRTransfer.scalarTerm n β u • 1 +
    PRTransfer.spectralFactor β u • PRTransfer.residual n β u

/-- Equations (4.69) and (4.74), indexed by u* = 0 and u* = -2/β. -/
noncomputable def PRTransfer.hamiltonian (n : ℕ) (branch : Bool) :
    PRTransfer.Operator (RatFunc ℂ) n :=
  let β := algebraMap (Polynomial ℂ) (RatFunc ℂ) Polynomial.X
  if branch then
    let uStar := -(2 : RatFunc ℂ) / β
    (uStar ^ (n - 2))⁻¹ • PRTransfer.residual n β uStar
  else
    -∑ i ∈ Finset.range (n - 1), PRTransfer.generator n β i

/-- Conjecture 4.19, arXiv:2206.14462v2, equation (4.87).
The generic direct sum of standard modules is faithful. The equation below
clears the monic denominator. Each root of the denominator must leave at
least one numerator nonzero as a polynomial in u, as in (4.96). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ branch : Bool,
    let h := PRTransfer.hamiltonian n branch
    let l := (minpoly (RatFunc ℂ) h).natDegree
    let toGeneric := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    let β : Polynomial (RatFunc ℂ) := Polynomial.C (toGeneric Polynomial.X)
    let u : Polynomial (RatFunc ℂ) := Polynomial.X
    ∃! data : Polynomial ℂ × (Fin (l - 1) → Polynomial (Polynomial ℂ)),
      data.1.Monic ∧
      (∀ b : ℂ, data.1.eval b = 0 →
        ∃ i, (data.2 i).map (Polynomial.evalRingHom b) ≠ 0) ∧
      Polynomial.C (toGeneric data.1) •
          (PRTransfer.transfer n β u - PRTransfer.scalarTerm n β u • 1) =
        PRTransfer.spectralFactor β u •
          ∑ i : Fin (l - 1), (data.2 i).map toGeneric •
            (h ^ (i.val + 1)).map Polynomial.C

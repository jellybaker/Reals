/-
Natural numbers built from just zero and successor.

This deliberately does not use Lean's built-in `Nat` for the carrier or for
the arithmetic operations below.  It is a small starting point for developing
the arithmetic needed later in the project.
-/
namespace RealsFromScratch

inductive Nat where
  | zero : Nat
  | succ : Nat → Nat
  deriving Repr, DecidableEq

namespace Nat

def one : Nat := succ zero

/-- Addition is defined by recursion on its second argument. -/
def add : Nat → Nat → Nat
  | a, zero => a
  | a, succ b => succ (add a b)

instance : HAdd Nat Nat Nat where
  hAdd := add

theorem add_zero (a : Nat) : add a zero = a := rfl

theorem zero_add (a : Nat) : add zero a = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [add, ih]

theorem succ_add (a b : Nat) : add (succ a) b = succ (add a b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [add, ih]

theorem add_succ (a b : Nat) : add a (succ b) = succ (add a b) := rfl

theorem add_assoc (a b c : Nat) : add (add a b) c = add a (add b c) := by
  induction c with
  | zero => rfl
  | succ c ih => simp [add, ih]

theorem add_comm (a b : Nat) : add a b = add b a := by
  induction b with
  | zero => exact (zero_add a).symm
  | succ b ih => rw [add_succ, succ_add, ih]

/-- Multiplication is repeated addition, recursively on its second argument. -/
def mul : Nat → Nat → Nat
  | _, zero => zero
  | a, succ b => add (mul a b) a

instance : HMul Nat Nat Nat where
  hMul := mul

theorem mul_zero (a : Nat) : mul a zero = zero := rfl

theorem zero_mul (a : Nat) : mul zero a = zero := by
  induction a with
  | zero => rfl
  | succ a ih => simp [mul, ih, zero_add]

theorem mul_succ (a b : Nat) : mul a (succ b) = add (mul a b) a := rfl

theorem mul_one (a : Nat) : mul a one = a := by
  rw [one, mul_succ, mul_zero, zero_add]

theorem one_mul (a : Nat) : mul one a = a := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [mul, ih, one, add_succ]

end Nat
end RealsFromScratch

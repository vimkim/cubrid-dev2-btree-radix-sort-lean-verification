import Radix.Encoding
import Radix.Memory

/-! These are successful proofs of failures in specific literal/unsafe readings
    of the prose. They are not failing tests and do not assume production code
    implements those readings. -/
namespace Radix.Counterexamples

structure Sample where
  first : Byte
  later : Byte
  oid : Nat
  deriving Repr, DecidableEq

def digits : List (Digit Sample) := [Sample.first, Sample.later]
def oidLE (a b : Sample) : Bool := decide (a.oid ≤ b.oid)
def fullLE := leBy digits oidLE

/-- Monotone first words do not imply monotone full keys. -/
theorem first_word_shortcut_unsound :
    let a : Sample := ⟨1, 9, 1⟩
    let b : Sample := ⟨1, 2, 2⟩
    a.first ≤ b.first ∧ fullLE a b = false := by decide

/-- Monotone keys alone do not discharge the ascending OID requirement. -/
theorem key_only_shortcut_unsound :
    let a : Sample := ⟨1, 1, 2⟩
    let b : Sample := ⟨1, 1, 1⟩
    a.first = b.first ∧ a.later = b.later ∧ fullLE a b = false := by decide

/-- Reversing a merely nonincreasing key run reverses equal-key OIDs too. -/
theorem reverse_equal_keys_unsound :
    let a : Sample := ⟨2, 0, 1⟩
    let b : Sample := ⟨2, 0, 2⟩
    let c : Sample := ⟨1, 0, 3⟩
    ([a, b, c].map Sample.first).Pairwise (fun x y => y ≤ x) ∧
    fullLE b a = false ∧ [a, b, c].reverse = [c, b, a] := by decide

/-- §7.1 complement plus §6.2 reversed comparison is a double reversal. -/
theorem descending_double_reversal :
    let small : Byte := 1
    let large : Byte := 2
    small < large ∧ complement large < complement small ∧
      ¬(complement small > complement large → small > large) := by decide

/-- An ordinary lexicographic byte comparator, with shorter prefixes first. -/
def bytesLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then bytesLE as bs else decide (a < b)

def padTo (size : Nat) (xs : List Nat) : List Nat :=
  xs ++ List.replicate (size - xs.length) 0

/-- Sufficient for the counterexample's lengths 1 and 9, both below 256. -/
def countWord (n : Nat) : List Nat := List.replicate 7 0 ++ [n]

/-- Literal §7.2 VARBIT table: round the VALUE byte count up to 8, then append
    the count. This conflicts with §7.1's domain-wide fixed key length. -/
def valueSizedVarbit (xs : List Nat) : List Nat :=
  padTo (((xs.length + 7) / 8) * 8) xs ++ countWord xs.length

/-- A longer zero extension is ordered before its prefix if the count-word
    location moves with value length. Domain-wide count placement repairs it. -/
theorem moving_count_word_unsound :
    let short := [1]
    let long := 1 :: List.replicate 8 0
    bytesLE short long = true ∧ bytesLE long short = false ∧
    bytesLE (padTo 24 (valueSizedVarbit short)) (padTo 24 (valueSizedVarbit long)) = false ∧
    bytesLE (padTo 16 short ++ countWord short.length)
      (padTo 16 long ++ countWord long.length) = true := by decide

end Radix.Counterexamples

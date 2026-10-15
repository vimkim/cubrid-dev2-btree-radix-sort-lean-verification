import Radix.Protocol

namespace Radix

/-- Families from §7.2. Time-zone metadata and currency metadata are outside
    the encoded value, as prescribed by that table. -/
inductive KeyKind where
  | unsigned (bytes : Nat)
  | signed (bytes : Nat)
  | ieee (bytes : Nat)
  | monetary
  | oid
  | bit
  | varbit
  | char
  | varchar
  | fixedNumeric (magnitudeBytes : Nat)
  | floatingNumeric
  | unsupported
  deriving DecidableEq, Repr

structure Domain where
  kind : KeyKind
  precision : Option Nat := none
  bytesPerChar : Nat := 1
  collation : Option Collation := none
  ignoreTrailingSpace : Bool := false
  deriving Repr

structure KeyPlan where
  byteLength : Nat
  countWord : Bool := false
  deriving DecidableEq, Repr

def KeyPlan.width (p : KeyPlan) : Nat := wordWidth p.byteLength
def KeyPlan.words (p : KeyPlan) : Nat := wordCount p.byteLength

def round8 (n : Nat) : Nat := (n + 7) / 8 * 8

/-- Domain selection is once per build (§2.5). The VARBIT plan explicitly uses
    the domain capacity, so its count word has one fixed position (§7.1).
    Fixed NUMERIC's magnitude width is input: the prose lists allowed widths,
    but does not specify the precision-to-width thresholds. -/
def planDomain (d : Domain) : Option KeyPlan :=
  match d.kind with
  | .unsigned n => if n = 2 ∨ n = 4 ∨ n = 8 then some ⟨n, false⟩ else none
  | .signed n => if n = 2 ∨ n = 4 ∨ n = 8 then some ⟨n, false⟩ else none
  | .ieee n => if n = 4 ∨ n = 8 then some ⟨n, false⟩ else none
  | .monetary | .oid => some ⟨8, false⟩
  | .floatingNumeric => some ⟨24, false⟩
  | .fixedNumeric n =>
    if n = 1 ∨ n = 5 ∨ n = 9 ∨ n = 13 ∨ n = 17 then some ⟨1 + n, false⟩ else none
  | .bit => d.precision.map (fun n => ⟨(n + 7) / 8, false⟩)
  | .varbit => d.precision.map (fun n => ⟨round8 ((n + 7) / 8) + 8, true⟩)
  | .char | .varchar =>
    match d.precision, d.collation with
    | some n, some _ =>
      let size := n * d.bytesPerChar
      let count := d.kind == .varchar && !d.ignoreTrailingSpace
      if size < 255 then some ⟨round8 size + (if count then 8 else 0), count⟩ else none
    | _, _ => none
  | .unsupported => none

/-- §8.2 stops at a column boundary rather than truncating that column's key. -/
def takeRadixColumns : Nat → List (Option KeyPlan) → List KeyPlan
  | _, [] => []
  | _, none :: _ => []
  | budget, some p :: ps =>
    if p.words = 0 ∨ budget < p.words then []
    else p :: takeRadixColumns (budget - p.words) ps

theorem column_word_budget (budget : Nat) (ps : List (Option KeyPlan)) :
    ((takeRadixColumns budget ps).map KeyPlan.words).sum ≤ budget := by
  induction ps generalizing budget with
  | nil => simp [takeRadixColumns]
  | cons p ps ih =>
    cases p with
    | none => simp [takeRadixColumns]
    | some p =>
      simp only [takeRadixColumns]
      split
      · simp
      · have ht := ih (budget - p.words)
        simp only [List.map_cons, List.sum_cons]
        omega

theorem planned_width (p : KeyPlan) : p.width = 2 ∨ p.width = 4 ∨ p.width = 8 := by
  simp only [KeyPlan.width, wordWidth]
  split <;> simp_all
  split <;> simp_all

end Radix

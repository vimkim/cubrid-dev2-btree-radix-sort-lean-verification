import Radix.Core

namespace Radix
abbrev Byte := Fin 256

def complement (b : Byte) : Byte := ⟨255 - b.val, by omega⟩

theorem complement_reverses (a b : Byte) :
    complement a ≤ complement b ↔ b ≤ a := by
  change 255 - a.val ≤ 255 - b.val ↔ b.val ≤ a.val
  have := a.isLt
  have := b.isLt
  omega

theorem complement_involutive (a : Byte) : complement (complement a) = a := by
  apply Fin.ext
  change 255 - (255 - a.val) = a.val
  have := a.isLt
  omega

/-- Arithmetic form of flipping the sign bit in a 2*m-value two's complement domain. -/
def signedValue (m bits : Nat) : Int :=
  if bits < m then (bits : Int) else (bits : Int) - 2 * (m : Int)

def signedKey (m bits : Nat) : Nat :=
  if bits < m then bits + m else bits - m

theorem signedKey_correct (m a b : Nat) (ha : a < 2 * m) (hb : b < 2 * m) :
    signedKey m a ≤ signedKey m b ↔ signedValue m a ≤ signedValue m b := by
  unfold signedKey signedValue
  split <;> split <;> omega

/-- Numeric comparison of a big-endian word agrees with byte lexicographic comparison. -/
theorem twoByteWord_correct (a b c d : Byte) :
    256 * a.val + b.val ≤ 256 * c.val + d.val ↔
      a.val < c.val ∨ (a.val = c.val ∧ b.val ≤ d.val) := by
  have := b.isLt
  have := d.isLt
  omega

/-- Big-endian numeric word; absent bytes in the final word are zero. -/
def wordAt (width index : Nat) (bytes : List Byte) : Nat :=
  ((List.range width).map fun i => (bytes[index * width + i]?.getD 0).val).foldl
    (fun acc b => acc * 256 + b) 0

def wordWidth (length : Nat) : Nat :=
  if length ≤ 2 then 2 else if length ≤ 4 then 4 else 8

def wordCount (length : Nat) : Nat := (length + wordWidth length - 1) / wordWidth length

/-- Explicit zero canonicalization. IEEE NaNs require a separate comparator policy. -/
def ieeeKey32 (bits : BitVec 32) : BitVec 32 :=
  if bits &&& 0x7fffffff = 0 then 0x80000000
  else if bits &&& 0x80000000 = 0 then bits ^^^ 0x80000000 else ~~~bits

theorem ieee_signed_zero_equal : ieeeKey32 0 = ieeeKey32 0x80000000 := by decide

theorem ieee_negative_one_before_zero :
    (ieeeKey32 0xbf800000).toNat < (ieeeKey32 0).toNat := by decide

theorem ieee_zero_before_one :
    (ieeeKey32 0).toNat < (ieeeKey32 0x3f800000).toNat := by decide

def ieeeKey64 (bits : BitVec 64) : BitVec 64 :=
  if bits &&& 0x7fffffffffffffff = 0 then 0x8000000000000000
  else if bits &&& 0x8000000000000000 = 0 then bits ^^^ 0x8000000000000000 else ~~~bits

theorem ieee64_signed_zero_equal :
    ieeeKey64 0 = ieeeKey64 0x8000000000000000 := by decide

/-- The record stores page/slot/volume; the comparator uses volume/page/slot.
    The nonnegative-field condition in §7.2 is represented by bounded naturals. -/
structure ObjectId where
  page : Fin 4294967296
  slot : Fin 65536
  volume : Fin 65536
  deriving DecidableEq, Repr

def ObjectId.rank (o : ObjectId) : Nat :=
  (o.volume.val * 4294967296 + o.page.val) * 65536 + o.slot.val

theorem oid_reordering_correct (a b : ObjectId) :
    a.rank ≤ b.rank ↔
      a.volume.val < b.volume.val ∨
      (a.volume = b.volume ∧ a.page.val < b.page.val) ∨
      (a.volume = b.volume ∧ a.page = b.page ∧ a.slot ≤ b.slot) := by
  have := a.page.isLt
  have := b.page.isLt
  have := a.slot.isLt
  have := b.slot.isLt
  simp only [ObjectId.rank, Fin.ext_iff, Fin.le_def]
  omega

/-- Bytewise collation transformations stated in §7.3. Their equivalence to the
    production collation tables is deliberately not assumed here. -/
inductive Collation where
  | binary | spaceZero | spaceZeroCaseFold
  deriving DecidableEq, Repr

def collate (mode : Collation) (b : Byte) : Byte :=
  if mode = .binary then b
  else if b = 32 then 0
  else if mode = .spaceZeroCaseFold ∧ 97 ≤ b.val ∧ b.val ≤ 122 then
    ⟨b.val - 32, by omega⟩
  else b

structure Row where
  cells : List (Option (List Byte))
  oid : Nat
  deriving Repr, DecidableEq

structure Column where
  index : Nat
  byteLength : Nat
  descending : Bool
  deriving Repr

/-- NULL has a separate tag. Each column has its own direction. Every byte of
    a NULL cell is constant, so the next column decides equal-NULL groups. -/
def columnDigits (c : Column) : List (Digit Row) :=
  let cell := fun r : Row => r.cells[c.index]?.join
  let tag : Digit Row := fun r =>
    let asc : Byte := if (cell r).isNone then 0 else 1
    if c.descending then complement asc else asc
  tag :: (List.range c.byteLength).map (fun i r =>
    let b := ((cell r).getD [])[i]?.getD 0
    if c.descending then complement b else b)

def compositeDigits (cs : List Column) : List (Digit Row) := cs.flatMap columnDigits

def oidLE (a b : Row) : Bool := decide (a.oid ≤ b.oid)

theorem oid_order : TotalPreorder oidLE := by
  constructor
  · intro a b c; simp only [oidLE, decide_eq_true_eq]; omega
  · intro a b; simp only [oidLE, Bool.or_eq_true, decide_eq_true_eq]; omega

def sortRows (columns : List Column) (rows : List Row) : List Row :=
  msd 64 oidLE (compositeDigits columns) rows

theorem sortRows_correct (columns : List Column) (rows : List Row) :
    (sortRows columns rows).Perm rows ∧
    (sortRows columns rows).Pairwise
      (fun a b => leBy (compositeDigits columns) oidLE a b = true) :=
  ⟨msd_perm _ _ _ _, msd_sorted _ _ oid_order _ _⟩

end Radix

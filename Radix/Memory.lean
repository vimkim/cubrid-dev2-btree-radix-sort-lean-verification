import Std

namespace Radix

/-- §4.2: two 4-byte slots and two cached words. -/
def reservation (wordWidth : Nat) : Nat := 8 + 2 * wordWidth

def align4 (n : Nat) : Nat := (n + 3) / 4 * 4

theorem align4_bounds (n : Nat) : n ≤ align4 n ∧ align4 n < n + 4 := by
  unfold align4
  omega

structure Arena where
  capacity : Nat
  fixedBytes : Nat
  recordBytes : Nat
  count : Nat
  wordWidth : Nat
  deriving Repr, DecidableEq

def Arena.used (a : Arena) : Nat :=
  a.fixedBytes + a.recordBytes + a.count * reservation a.wordWidth

def Arena.Valid (a : Arena) : Prop := a.used ≤ a.capacity

instance (a : Arena) : Decidable a.Valid := inferInstanceAs (Decidable (a.used ≤ a.capacity))

/-- §2.3: reserve includes the metadata for the next record before get_fn writes.
    `none` means flush, or use the existing BIGONE path for an oversized record. -/
def Arena.reserve (a : Arena) : Option Nat :=
  if a.used + reservation a.wordWidth ≤ a.capacity then
    some (a.capacity - a.used - reservation a.wordWidth)
  else none

/-- Records grow upward; the complete slot/word reservation grows downward.
    This is interval arithmetic, not a C pointer or allocator model. -/
def Arena.accept (a : Arena) (recordLength : Nat) : Option Arena :=
  let b := { a with recordBytes := a.recordBytes + align4 recordLength, count := a.count + 1 }
  if b.Valid then some b else none

theorem accept_preserves_capacity (a b : Arena) (length : Nat)
    (h : a.accept length = some b) : b.Valid := by
  unfold Arena.accept at h
  dsimp only at h
  split at h
  · cases h; assumption
  · contradiction

def Arena.reset (a : Arena) : Arena := { a with recordBytes := 0, count := 0 }

theorem reset_valid (a : Arena) (h : a.Valid) : a.reset.Valid := by
  simp only [Arena.Valid, Arena.used, Arena.reset, Nat.zero_mul, Nat.add_zero] at *
  omega

/-- §4.3: each pending non-root range has at least 65 records. Disjointness
    must establish that their total count is no greater than the run count. -/
theorem pending_mass_bound (sizes : List Nat) (n : Nat)
    (large : ∀ s ∈ sizes, 65 ≤ s) (disjoint_mass : sizes.sum ≤ n) :
    sizes.length ≤ n / 65 := by
  have hm : sizes.length * 65 ≤ sizes.sum := by
    clear disjoint_mass
    induction sizes with
    | nil => simp
    | cons s ss ih =>
      have hs := large s (by simp)
      have ht := ih (fun t ht => large t (by simp [ht]))
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

/-- A depth-first stack retains at most 255 siblings at each byte depth. -/
theorem pending_depth_bound (siblings : List Nat) (keyLength : Nat)
    (fanout : ∀ s ∈ siblings, s ≤ 255) (depth : siblings.length ≤ keyLength) :
    1 + siblings.sum ≤ 1 + 255 * keyLength := by
  have hm : siblings.sum ≤ 255 * siblings.length := by
    clear depth
    induction siblings with
    | nil => simp
    | cons s ss ih =>
      have hs := fanout s (by simp)
      have ht := ih (fun t ht => fanout t (by simp [ht]))
      simp only [List.length_cons, List.sum_cons]
      omega
  omega

def stackEntries (keyLength maxRecords : Nat) : Nat :=
  1 + min (255 * keyLength) (maxRecords / 65)

theorem stackEntries_sufficient (pending keyLength maxRecords : Nat)
    (byDepth : pending ≤ 255 * keyLength) (byMass : pending ≤ maxRecords / 65) :
    1 + pending ≤ stackEntries keyLength maxRecords := by
  unfold stackEntries
  omega

/-- A noncircular safe upper estimate uses the buffer before reserving the stack.
    It can overreserve slightly, but cannot underestimate the record count. -/
def conservativeMaxRecords (capacity fixedBytes minFootprint : Nat) : Nat :=
  (capacity - fixedBytes) / minFootprint

theorem conservativeMaxRecords_safe (capacity fixedBytes minFootprint n stackBytes : Nat)
    (positive : 0 < minFootprint)
    (fits : fixedBytes + stackBytes + n * minFootprint ≤ capacity) :
    n ≤ conservativeMaxRecords capacity fixedBytes minFootprint := by
  unfold conservativeMaxRecords
  apply (Nat.le_div_iff_mul_le positive).mpr
  omega

/-- The printed 0.62% bound omits the additive root entry. This is the valid
    integer form of the general bound, including that entry. -/
theorem stack_bytes_upper (keyLength n : Nat) :
    16 * stackEntries keyLength n ≤ 16 + 16 * (n / 65) := by
  unfold stackEntries
  omega

/-- A 4096-byte buffer with the document's 40-byte minimum footprint admits
    100 records after 56 context bytes and two 16-byte stack entries. -/
theorem stack_percentage_counterexample :
    stackEntries 8 100 = 2 ∧
    56 + 16 * stackEntries 8 100 + 100 * 40 ≤ 4096 ∧
    16 * stackEntries 8 100 * 10000 > 62 * 4096 := by decide

end Radix

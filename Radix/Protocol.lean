import Radix.Encoding
import Radix.Memory

namespace Radix

inductive SortMethod where
  | compare | auto | radix
  deriving DecidableEq, Repr

def chooseSorter (method : SortMethod) (supported : Bool) : SortMethod :=
  if method = .compare ∨ !supported then .compare else .radix

theorem unsupported_falls_back (method : SortMethod) : chooseSorter method false = .compare := by
  simp [chooseSorter]

structure FillingRun where
  arena : Arena
  rows : List Row
  count_matches : arena.count = rows.length
  valid : arena.Valid

def initRun (capacity fixedBytes width : Nat) : Option FillingRun :=
  let arena : Arena := ⟨capacity, fixedBytes, 0, 0, width⟩
  if h : arena.Valid then some ⟨arena, [], rfl, h⟩ else none

structure ReservedRun where
  filling : FillingRun
  available : Nat
  reserved : filling.arena.reserve = some available

/-- §2's reserve/accept protocol makes writing before reserving unrepresentable. -/
def reserveRun (r : FillingRun) : Option ReservedRun :=
  match h : r.arena.reserve with
  | none => none
  | some n => some ⟨r, n, h⟩

def acceptRun (r : ReservedRun) (row : Row) (length : Nat) : Option FillingRun :=
  if align4 length ≤ r.available then
    match h : r.filling.arena.accept length with
    | none => none
    | some arena =>
      some ⟨arena, r.filling.rows ++ [row], by
        unfold Arena.accept at h
        dsimp only at h
        split at h
        · cases h
          simp [r.filling.count_matches]
        · contradiction, accept_preserves_capacity _ _ _ h⟩
  else none

/-- The output cursor models `sort → next* → reset`; emitted plus pending
    records always equal the sorted run. -/
structure OutputRun where
  arena : Arena
  valid : arena.Valid
  original : List Row
  emitted : List Row
  pending : List Row
  columns : List Column
  conservation : emitted ++ pending = sortRows columns original

def sortRun (r : FillingRun) (columns : List Column) : OutputRun :=
  ⟨r.arena, r.valid, r.rows, [], sortRows columns r.rows, columns, rfl⟩

def nextRun (r : OutputRun) : Option (Row × OutputRun) :=
  match h : r.pending with
  | [] => none
  | a :: rest =>
    some (a, { r with
      emitted := r.emitted ++ [a]
      pending := rest
      conservation := by simpa [List.append_assoc, ← h] using r.conservation })

theorem nextRun_progress (r after : OutputRun) (row : Row)
    (h : nextRun r = some (row, after)) :
    after.pending.length + 1 = r.pending.length ∧
      after.emitted = r.emitted ++ [row] := by
  unfold nextRun at h
  split at h
  · contradiction
  · cases h
    simp_all

theorem drained_output_correct (r : OutputRun) (drained : r.pending = []) :
    r.emitted.Perm r.original ∧
    r.emitted.Pairwise
      (fun a b => leBy (compositeDigits r.columns) Radix.oidLE a b = true) := by
  have heq : r.emitted = sortRows r.columns r.original := by
    simpa [drained] using r.conservation
  rw [heq]
  exact sortRows_correct _ _

/-- Reset is permitted after all output has been consumed. -/
def resetRun (r : OutputRun) : Option FillingRun :=
  if r.pending.isEmpty then
    some ⟨r.arena.reset, [], rfl, reset_valid r.arena r.valid⟩
  else none

/-- Cache slot and word together. Stable scatter must preserve this pairing. -/
structure Cached (α : Type) where
  record : α
  word : Nat

def cacheWords (encode : α → Nat) (xs : List α) : List (Cached α) :=
  xs.map (fun a => ⟨a, encode a⟩)

theorem cache_valid (encode : α → Nat) (xs : List α) :
    ∀ item ∈ cacheWords encode xs, item.word = encode item.record := by
  simp [cacheWords]

/-- A stable bucket never changes relative input order. Pair permutation in
    Core.collect_perm then preserves both slots and their attached words. -/
theorem stable_bucket (d : Digit α) (value : Fin 256) (xs : List α) :
    (xs.filter (fun x => d x == value)).Sublist xs := List.filter_sublist

end Radix

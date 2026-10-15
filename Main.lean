import Radix

open Radix

def byte (n : Nat) : Byte := ⟨n % 256, Nat.mod_lt _ (by decide)⟩

def columns : List Column := [⟨0, 2, false⟩, ⟨1, 2, true⟩, ⟨2, 1, false⟩]

def generated (n : Nat) : List Row :=
  (List.range n).map fun i =>
    ⟨[if i % 7 = 0 then none else some [byte (i * 17 % 13), byte (i % 3)],
      if i % 11 = 0 then none else some [byte (i * 5 % 17), byte (i % 4)],
      some [byte (i % 2)]], n - i⟩

def check (name : String) (ok : Bool) : IO Unit := do
  unless ok do throw (IO.userError s!"FAIL: {name}")
  IO.println s!"PASS: {name}"

def checkSort (name : String) (cs : List Column) (rows : List Row) : IO Unit := do
  let actual := sortRows cs rows
  let expected := rows.mergeSort (leBy (compositeDigits cs) Radix.oidLE)
  check name (actual == expected)
  check s!"{name}, reversed arrival" (sortRows cs rows.reverse == expected)

def protocolCheck : Bool := Id.run do
  let some initial := initRun 4096 88 8 | return false
  let some reserved := reserveRun initial | return false
  let row : Row := ⟨[some [byte 7]], 42⟩
  let some filling := acceptRun reserved row 40 | return false
  let output := sortRun filling [⟨0, 1, false⟩]
  if (resetRun output).isSome then return false
  let some (actual, after) := nextRun output | return false
  let some reset := resetRun after | return false
  return actual == row && after.pending.isEmpty && (nextRun after).isNone &&
    reset.rows.isEmpty && reset.arena.count == 0 && reset.arena.used == 88

def main : IO Unit := do
  for n in [0, 1, 2, 63, 64, 65, 130, 512] do
    checkSort s!"ASC/DESC/NULL, n={n}" columns (generated n)
  let equalRows := (List.range 130).map fun i =>
    ({ cells := [some [byte 7]], oid := (i * 37) % 131 } : Row)
  checkSort "equal keys, shuffled OIDs" [⟨0, 1, false⟩] equalRows
  let longRows := (List.range 130).map fun i =>
    ({ cells := [some (List.replicate 17 (byte 65) ++ [byte (129 - i)])], oid := i } : Row)
  checkSort "18-byte key with a 17-byte common prefix" [⟨0, 18, false⟩] longRows
  let ds := (compositeDigits columns).take 2
  let suffix := leBy ((compositeDigits columns).drop 2) Radix.oidLE
  let rows := generated 130
  check "unsupported suffix comparator fallback"
    (msd 64 suffix ds rows == rows.mergeSort (leBy (compositeDigits columns) Radix.oidLE))
  check "64-word composite budget"
    ((takeRadixColumns 64 (List.replicate 65 (some (⟨8, false⟩ : KeyPlan)))).length == 64)
  check "unsupported column ends radix prefix"
    ((takeRadixColumns 64 [some ⟨4, false⟩, none, some ⟨4, false⟩]).length == 1)
  check "VARBIT count word uses domain capacity"
    (planDomain ⟨.varbit, some 72, 1, none, false⟩ == some ⟨24, true⟩)
  check "string rejection at 255 domain bytes"
    ((planDomain ⟨.varchar, some 255, 1, some .binary, false⟩).isNone)
  let arena : Arena := ⟨4096, 88, 0, 0, 8⟩
  check "accept rejects overflowing record" ((arena.accept 4096).isNone)
  check "accept reserves both word and slot arrays"
    ((arena.accept 40).map Arena.used == some 152)
  check "init/reserve/accept/sort/next/reset lifecycle" protocolCheck
  IO.println "All executable checks passed. Universal properties are checked by lake build."

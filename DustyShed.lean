module

import Std.Data.HashMap.Basic
import File.List
public import Solver

def readItem : File.List.ReadItem Nat where
  read handle := do
    let line ← handle.getLine
    let bytesRead := line.utf8ByteSize
    let trimmedLine := line.trimAscii

    if bytes_read_gt_zero : bytesRead > 0 then
      match (String.Slice.toNat? trimmedLine) with
        | .some val => pure <|
          {
            value := val
            bytesRead := bytesRead
            bytes_read_gt_zero := bytes_read_gt_zero
          }
        | .none => throw <| IO.userError s!"expected a number, got '{trimmedLine}'"
    else
      throw <| IO.userError "unexpected eof"

def incrementOptionalNat (x : Option Nat) : Option Nat :=
  match x with
  | none => some 1
  | some y => some (y + 1)

def addToSet (s : Std.HashMap Nat Nat) (val : Nat) : IO <| Std.HashMap Nat Nat :=
  pure <| s.alter val incrementOptionalNat

instance ordByValue : Ord (Nat × Nat) where
  compare x y :=
    match x with
    | .mk _ x =>
      match y with
      | .mk _ y =>
        Ord.compare x y

instance ordByValueRev : Ord (Nat × Nat) where
  compare x y :=
    match x with
    | .mk _ x =>
      match y with
      | .mk _ y =>
        Ord.compare y x

namespace DustyShed

public def first : Solver where
  outputType := Nat
  solve inputFile := do
    let iter := File.List.createReader inputFile readItem
    let map ← Std.IterM.foldM addToSet Std.HashMap.emptyWithCapacity iter
    let ordered := map.toArray.qsortOrd (ord := ordByValueRev)

    pure (ordered[0]!.fst * ordered[1]!.fst * ordered[2]!.fst)

public def second : Solver where
  outputType := Nat
  solve inputFile := do
    let iter := File.List.createReader inputFile readItem
    let map ← Std.IterM.foldM addToSet Std.HashMap.emptyWithCapacity iter
    let ordered := map.toArray.qsortOrd (ord := ordByValue)

    pure (ordered[0]!.fst * ordered[1]!.fst * ordered[2]!.fst)

end DustyShed

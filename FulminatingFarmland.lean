module

import Std.Data.HashMap.Basic
import File.List
public import Solver

import FulminatingFarmland.NextWaypoint

inductive WaypointColor where
| red
| orange
| yellow
| green
| blue
| violet
deriving instance BEq for WaypointColor
deriving instance Hashable for WaypointColor

def WaypointColor.toPosition (waypointColor : WaypointColor) : Fin 6 :=
  match waypointColor with
  | .red => 0
  | .orange => 1
  | .yellow => 2
  | .green => 3
  | .blue => 4
  | .violet => 5

def WaypointColor.prev (waypointColor : WaypointColor) : WaypointColor :=
  match waypointColor with
  | .red => .violet
  | .orange => .red
  | .yellow => .orange
  | .green => .yellow
  | .blue => .green
  | .violet => .blue

inductive WaypointColor.ParseError where
| invalidCharacter

instance : ToString WaypointColor.ParseError where
  toString _ := "invalid character, expected one of r, o, y, g, b, v"

def WaypointColor.parse (byte : UInt8) : Except WaypointColor.ParseError WaypointColor :=
  match byte with
  | 114 => .ok .red
  | 111 => .ok .orange
  | 121 => .ok .yellow
  | 103 => .ok .green
  | 98 => .ok .blue
  | 118 => .ok .violet
  | _ => .error .invalidCharacter

def readItem : File.List.ReadItem WaypointColor where
  read handle := do
    let bytes ← handle.read 1

    if has_byte : bytes.size > 0 then
      match (WaypointColor.parse bytes[0]) with
        | .ok val => pure <|
          {
            value := val
            bytesRead := 1
            bytes_read_gt_zero := by simp
          }
        | .error error => throw <| IO.userError <| toString error
    else
      throw <| IO.userError "unexpected eof"

def addNextWaypointDistanceM (acc : Nat) (val : WaypointColor) : IO Nat :=
  pure <| FulminatingFarmland.NextWaypointResult.value <| FulminatingFarmland.nextWaypoint acc 6 val.toPosition (by simp)

def incrementOptionalNat (x : Option Nat) : Option Nat :=
  match x with
  | none => some 1
  | some y => some (y + 1)

def addWaypointToMapM (acc : Std.HashMap WaypointColor Nat) (val : WaypointColor) : IO <| Std.HashMap WaypointColor Nat :=
  pure <| acc.alter val incrementOptionalNat

partial def computeDistance (map : Std.HashMap WaypointColor Nat) (shift : Fin 6 := 5) (last : WaypointColor := .red) : Nat :=
  if map.size = 0 then
    0
  else
    let count := map.getD last 0
    if count > 0 then
      (shift + 1 + 6 * (count - 1)) + computeDistance (map.erase last) 4 last.prev
    else if shift > 0 then
      computeDistance (map.erase last) (shift - 1) last.prev
    else
      0

namespace FulminatingFarmland

public def first : Solver where
  outputType := Nat
  solve inputFile := do
    let iter := File.List.createReader inputFile readItem
    Std.IterM.foldM addNextWaypointDistanceM 0 iter

public def second : Solver where
  outputType := Nat
  solve inputFile := do
    let iter := File.List.createReader inputFile readItem
    let waypointCounts ← Std.IterM.foldM addWaypointToMapM Std.HashMap.emptyWithCapacity iter

    pure <| computeDistance waypointCounts

end FulminatingFarmland

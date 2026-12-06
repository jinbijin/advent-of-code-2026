module

public import Solver

namespace File.List

public structure ReadItemResult (item : Type) where
  value : item
  bytesRead : Nat
  bytes_read_gt_zero : bytesRead > 0

public structure ReadItem (item : Type) where
  read (handle : IO.FS.Handle) : IO <| ReadItemResult item

public structure Reader (item : Type) where
  handle : IO.FS.Handle
  bytesLeft : Nat
  readItem : ReadItem item

public instance Reader.iterBytesLeftLtWfRel : WellFoundedRelation (Std.IterM (α := Reader item) m β) :=
  invImage (Reader.bytesLeft ∘ Std.IterM.internalState) Nat.lt_wfRel

public structure Reader.IteratorNext (item : Type) (prev : Reader item) where
  next : Reader item
  less_bytes_left : prev.bytesLeft > next.bytesLeft

public def Reader.next (prev : Reader item) (byteCount : Nat) (prev_pos_bytes_left : prev.bytesLeft > 0) (pos_byte_count : byteCount > 0)
  : Reader.IteratorNext item prev :=
  {
    next := {
      handle := prev.handle
      bytesLeft := prev.bytesLeft - byteCount
      readItem := prev.readItem
    },
    less_bytes_left := by grind
  }

public instance : Std.Iterator (Reader item) IO item where
  IsPlausibleStep iter
    | .yield iter' _ => Reader.iterBytesLeftLtWfRel.rel iter' iter
    | .skip _ => False
    | .done => True
  step iter :=
    if iter.internalState.bytesLeft == 0 then
      pure <| .deflate <| .done (by simp)
    else do
      let result ← iter.internalState.readItem.read iter.internalState.handle

      if expected_bytes_read : iter.internalState.bytesLeft >= result.bytesRead then
        let nextState := iter.internalState.next result.bytesRead
          (
            by
              let p := result.bytes_read_gt_zero
              grind
          )
          (by exact result.bytes_read_gt_zero)
        let next : Std.IterM (α := Reader item) IO item := Std.IterM.mk <| nextState.next
        pure <| .deflate <| .yield next result.value (by exact nextState.less_bytes_left)
      else
        throw <| IO.userError "unexpected eof"

def Reader.instFinitenessRelation : Std.Iterators.FinitenessRelation (Reader item) IO where
  Rel := Reader.iterBytesLeftLtWfRel.rel
  wf := Reader.iterBytesLeftLtWfRel.wf
  subrelation { it it' } h := (
    by
      cases h with | intro w p
      cases p with | intro l
      cases w with
      | skip => contradiction
      | done => contradiction
      | yield =>
        cases l
        assumption
  )

def Reader.instProductivenessRelation : Std.Iterators.ProductivenessRelation (Reader item) IO where
  Rel := emptyWf.rel
  wf := emptyWf.wf
  subrelation h := by cases h

public instance : Std.Iterators.Finite (Reader item) IO :=
  by exact Std.Iterators.Finite.of_finitenessRelation Reader.instFinitenessRelation

public instance : Std.Iterators.Productive (Reader item) IO :=
  by exact Std.Iterators.Productive.of_productivenessRelation Reader.instProductivenessRelation

public instance [Monad n] : Std.IteratorLoop (Reader item) IO n :=
  .defaultImplementation

public def createReader (inputFile : Solver.InputFile) (readItem : ReadItem item) : Std.IterM (α := Reader item) IO item :=
  Std.IterM.mk {
    handle := inputFile.handle
    bytesLeft := inputFile.byteSize
    readItem := readItem
  }

end File.List

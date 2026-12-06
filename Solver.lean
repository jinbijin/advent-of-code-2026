module

namespace Solver

public structure InputFile where
  handle : IO.FS.Handle
  byteSize : Nat

end Solver

public structure Solver where
  outputType : Type
  [toString : ToString outputType]
  solve (inputFile : Solver.InputFile) : IO outputType

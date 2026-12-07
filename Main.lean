import Solver
import DustyShed
import FulminatingFarmland

inductive PuzzleType where
| dustyShed
| fulminatingFarmland

inductive PuzzleType.ParseError where
| invalidOption

instance : ToString PuzzleType.ParseError where
  toString _ := "invalid puzzle type"

def PuzzleType.dirName (puzzleType : PuzzleType) : String :=
  match puzzleType with
  | .dustyShed => "DustyShed"
  | .fulminatingFarmland => "FulminatingFarmland"

def PuzzleType.parse (value : String) : Except PuzzleType.ParseError PuzzleType :=
  match value with
  | "DustyShed" => .ok .dustyShed
  | "FulminatingFarmland" => .ok .fulminatingFarmland
  | _ => .error .invalidOption

inductive PuzzlePart where
| first
| second

inductive PuzzlePart.ParseError where
| invalidOption

instance : ToString PuzzlePart.ParseError where
  toString _ := "invalid puzzle part, expected 1 or 2"

def PuzzlePart.parse (value : String) : Except PuzzlePart.ParseError PuzzlePart :=
  match value with
  | "1" => .ok .first
  | "2" => .ok .second
  | _ => .error .invalidOption

structure CliConfig where
  puzzle : PuzzleType
  part : PuzzlePart
  inputFile : String

def CliConfig.filePath (config : CliConfig) : IO System.FilePath := do
  let cwd ← IO.Process.getCurrentDir
  pure <| ((cwd.join "Inputs").join config.puzzle.dirName).join config.inputFile

def CliConfig.getSolver (config : CliConfig) : Solver :=
  match (config.puzzle, config.part) with
  | (.dustyShed, .first) => DustyShed.first
  | (.dustyShed, .second) => DustyShed.second
  | (.fulminatingFarmland, .first) => FulminatingFarmland.first
  | (.fulminatingFarmland, .second) => FulminatingFarmland.second

inductive CliConfig.ParseError where
  | invalidPuzzleType (_ : PuzzleType.ParseError)
  | invalidPuzzlePart (_ : PuzzlePart.ParseError)
  | invalidArguments

instance : ToString CliConfig.ParseError where
  toString error :=
    match error with
    | .invalidArguments => "invalid arguments"
    | .invalidPuzzleType error => toString error
    | .invalidPuzzlePart error => toString error

def parseConfigProps (puzzle : String) (part : String) (inputFile : String) : Except CliConfig.ParseError CliConfig :=
  match PuzzleType.parse puzzle with
  | .error error => .error <| .invalidPuzzleType error
  | .ok puzzle =>
    match PuzzlePart.parse part with
    | .error error => .error <| .invalidPuzzlePart error
    | .ok part => .ok { puzzle, part, inputFile }

def parseConfig (args : List String) : Except CliConfig.ParseError CliConfig :=
  match args with
  | [puzzle, part] => parseConfigProps puzzle part "Input"
  | [puzzle, part, inputFile] => parseConfigProps puzzle part inputFile
  | _ => .error .invalidArguments

def main (args : List String) : IO Unit := do
  match parseConfig args with
  | .error error => do
    IO.eprintln <| toString error
    IO.Process.exit 1
  | .ok config => do
    let path ← config.filePath
    let metadata ← path.metadata
    IO.FS.withFile path IO.FS.Mode.read fun handle => do
      let inputFile : Solver.InputFile := { handle, byteSize := metadata.byteSize.toNat }
      let solver := config.getSolver
      let solution ← solver.solve inputFile

      letI : ToString solver.outputType := solver.toString
      IO.println solution

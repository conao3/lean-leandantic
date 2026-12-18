import Examples

open Leandantic

def main : IO Unit := do
  match User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"owner\"}" with
  | .ok u =>
    IO.println s!"{u}"
    IO.println u.dumpJson
  | .error e => IO.println e
  match User.validateJson "{\"name\": 42, \"age\": 17, \"admin\": \"yes\"}" with
  | .ok u => IO.println s!"{u}"
  | .error e =>
    IO.println e
    IO.println e.toJson.pretty

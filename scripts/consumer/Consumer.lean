import Leandantic
open Leandantic
open scoped Leandantic.Syntax

model Customer where
  id : Nat
  name : String (minLength := 1)

abbrev customers := TypeAdapter.ofType (List Customer)

example (xs : List Customer) : customers.validate (customers.dumpJsonValue xs) = .ok xs :=
  customers.validate_dumpJsonValue xs

#eval (customers.validateJson "[{\"id\":1,\"name\":\"Ada\"}]").map customers.dumpJson

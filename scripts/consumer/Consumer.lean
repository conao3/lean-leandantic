import Leandantic
open Leandantic

leandantic_model Customer where
  id : Nat
  name : Codec.string.minLength 1

abbrev customers := TypeAdapter.ofType (List Customer)

example (xs : List Customer) : customers.validate (customers.dumpJsonValue xs) = .ok xs :=
  customers.validate_dumpJsonValue xs

#eval (customers.validateJson "[{\"id\":1,\"name\":\"Ada\"}]").map customers.dumpJson

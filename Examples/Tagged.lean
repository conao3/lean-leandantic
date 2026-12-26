import Leandantic

namespace Messaging
open Leandantic
open scoped Leandantic.Syntax

model Message (extra := .forbid, derive := true) where
  body : String (minLength := 1)
  priority as "level" : Nat

inductive Event where
  | idle
  | retry (seconds : Nat)
  | sent (message : Message)
  deriving BEq, Repr

derive_tagged Event (discriminator := "kind") [sent => "message.sent"]

model Batch (derive := true) where
  events : List Event

end Messaging

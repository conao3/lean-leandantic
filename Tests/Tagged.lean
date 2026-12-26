import Tests.Support

open Lean Leandantic Messaging

namespace Tests.Tagged

inductive Reply where
  | done
  | pending (next : Option Event)
  deriving BEq

derive_tagged Reply

example : LawfulDefaultCodec (Option Reply) := inferInstance
example (a : Event) : fromJson? (toJson a) = .ok a := Event.fromJson_toJson a
example (a : Messaging.Batch) : Messaging.Batch.validate (Messaging.Batch.dumpJsonValue a) = .ok a :=
  Messaging.Batch.validate_dumpJsonValue a

inductive Bad where
  | left
  | right

/-- error: discriminator conflicts with payload field 'value' -/
#guard_msgs in
derive_tagged Bad (discriminator := "value")

/-- error: duplicate union tag "left" -/
#guard_msgs in
derive_tagged Bad [right => "left"]

/-- error: duplicate constructor alias -/
#guard_msgs in
derive_tagged Bad [left => "a", left => "b"]

/-- error: unknown constructor for Bad -/
#guard_msgs in
derive_tagged Bad [other => "a"]

private def atPath (j : Json) (keys : List String) : Option Json :=
  keys.foldlM (fun v k => (v.getObjVal? k).toOption) j

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== tagged unions =="
  let sent := r#"{"kind":"message.sent","value":{"body":"hello","level":3}}"#
  let values : List Event := [.idle, .retry 2, .sent ⟨⟨"hello", by decide⟩, 3⟩]
  for a in values, input in [r#"{"kind":"idle"}"#, r#"{"kind":"retry","value":2}"#, sent] do
    check ref s!"tagged variant {input}"
      (some (toJson a) == (Json.parse input).toOption &&
       (Event.validateJson input).toOption == some a &&
       (fromJson? (α := Event) (toJson a)).toOption == some a &&
       (Event.adapter.withStrict.validateJson (Event.dumpJson a)).toOption == some a)
  check ref "default discriminator and explicit nullable payload"
    ((Reply.validateJson r#"{"type":"pending","value":null}"#).toOption == some (.pending none) &&
     codesOf (Reply.validateJson r#"{"type":"pending"}"#) == ["missing"])
  check ref "tag-only variant ignores undeclared keys and strips them on dump"
    ((Event.validateJson r#"{"kind":"idle","value":1,"other":true}"#).toOption.map Event.dumpJsonValue
      == some (Json.mkObj [("kind", .str "idle")]))
  check ref "Lean FromJson rejects unknown tags"
    (!(fromJson? (α := Event) (Json.mkObj [("kind", .str "other")])).isOk)
  let nested := Reply.pending (some (.retry 5))
  check ref "nested union round trip"
    ((Reply.validateJson (Reply.dumpJson nested)).toOption == some nested)
  for (input, code, loc) in [
      ("[]", "model_type", "<root>"),
      ("{}", "missing", "kind"),
      (r#"{"kind":null}"#, "string_type", "kind"),
      (r#"{"kind":"sent","value":false}"#, "enum", "kind"),
      (r#"{"kind":"retry"}"#, "missing", "value"),
      (r#"{"kind":"retry","value":false}"#, "nat_type", "value"),
      (r#"{"kind":"message.sent","value":[]}"#, "model_type", "value")] do
    let r := Event.validateJson input
    check ref s!"reject {input}" (codesOf r == [code] && locsOf r == [loc])
  let lax := r#"{"kind":"message.sent","value":{"body":"ok","level":"4"}}"#
  let strict := Event.adapter.withStrict.validateJson lax
  check ref "strictness reaches payload models"
    ((Event.validateJson lax).isOk && codesOf strict == ["nat_type"] && locsOf strict == ["value.level"])
  let bad := Messaging.Batch.validateJson
    r#"{"events":[{"kind":"bad"},{"kind":"message.sent","value":{"body":"","extra":2}}]}"#
  check ref "list, union and payload errors accumulate with aliases"
    (codesOf bad == ["enum", "string_too_short", "missing", "extra_forbidden"] &&
     locsOf bad == ["events[0].kind", "events[1].value.body", "events[1].value.level",
       "events[1].value.extra"])
  check ref "duplicate discriminator policy"
    (codesOf (Event.validateJson r#"{"kind":"idle","kind":"retry"}"# { rejectDuplicateKeys := true })
      == ["json_duplicate_key"])
  let s := Event.jsonSchema
  check ref "schema export and inline embedding"
    ((Json.parse Event.jsonSchemaString).toOption == some s &&
     atPath s ["$schema"] == some (.str JsonSchema.draft202012) &&
     atPath s ["discriminator", "propertyName"] == some (.str "kind") &&
     atPath Messaging.Batch.jsonSchema ["properties", "events", "items"] == some Event.codec.jsonSchema)
  check ref "oneOf branches constrain tags and require the matching payload"
    (match atPath s ["oneOf"] with
     | some (.arr #[idle, retry, msg]) =>
       atPath idle ["required"] == some (toJson ["kind"]) &&
       atPath idle ["properties", "kind", "const"] == some (.str "idle") &&
       atPath retry ["properties", "kind", "const"] == some (.str "retry") &&
       atPath retry ["properties", "value"] == some Codec.nat.jsonSchema &&
       atPath msg ["required"] == some (toJson ["kind", "value"]) &&
       atPath msg ["properties", "kind", "const"] == some (.str "message.sent") &&
       atPath msg ["properties", "value"] == some (Codec.model Messaging.Message).jsonSchema
     | _ => false)

end Tests.Tagged

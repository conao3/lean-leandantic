import Tests.Support

open Leandantic

namespace Tests.Adapter

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== checked defaults and top-level TypeAdapter =="
  check ref "invalid omitted nested defaults are rejected at aliased, list and option paths"
    (let r := DefaultsEnvelope.validateJson "{}"
     locsOf r == ["primary_range.end", "ranges[0].end", "fallback.end"] &&
       codesOf r == ["bad_order", "bad_order", "bad_order"])
  check ref "valid nested defaults pass; explicit null overrides optional default"
    ((GoodDefaultsEnvelope.validateJson "{}").isOk &&
      (GoodDefaultsEnvelope.validateJson "{\"fallback\":null}").toOption.any
        (fun e => e.fallback.isNone && e.range.high == 2 && e.ranges.length == 1))
  check ref "cross-field check path uses wire alias and strictness still propagates"
    (let r := DefaultsEnvelope.validateJson
       "{\"primary_range\":{\"low\":\"1\",\"end\":2},\"ranges\":[{\"low\":2,\"end\":3}],\"fallback\":null}"
     locsOf r == ["primary_range.low"] && codesOf r == ["nat_type"])
  let primitive := TypeAdapter.ofType Int
  check ref "adapter validates a signed scalar without a wrapper"
    ((primitive.validateJson "-34").toOption == some (-34) &&
     (primitive.validateJson "\"-34\"").toOption == some (-34) &&
     ({ primitive with strict := true }.validateJson "\"-34\"").isOk == false)
  let list := TypeAdapter.ofType (List (Option Nat))
  check ref "adapter type shorthand composes and emits top-level array and item schemas"
    ((list.validateJson "[null,\"42\",3]").toOption == some [none, some 42, some 3] &&
      (list.jsonSchema.getObjVal? "type").toOption.map Lean.Json.compress == some "\"array\"" &&
      (list.jsonSchema.getObjVal? "items").isOk && (list.jsonSchema.getObjVal? "$schema").isOk)
  check ref "adapter top-level checked list gives all structured errors in order"
    (let r := arrayAdapter.validateJson "[{\"low\":9,\"end\":2},{\"low\":\"2\",\"end\":3},{}]"
     codesOf r == ["bad_order", "nat_type", "missing", "missing"] &&
       locsOf r == ["[0].end", "[1].low", "[2].low", "[2].end"])
  check ref "adapter retains title, accepts no accidental wrapper and honors JSON text options"
    (let dup := { arrayAdapter with input := { rejectDuplicateKeys := true } }
     let tight := { arrayAdapter with input := { limits := { maxBytes := 2 } } }
     let r := dup.validateJson "[{\"low\":0,\"low\":1,\"end\":2}]"
     codesOf r == ["json_duplicate_key"] && locsOf r == ["[0].low"] &&
       (errOf r).any (fun e => e.title == "Ranges" && e.errors[0]?.map ErrorDetail.pointer == some "/0/low") &&
       codesOf (tight.validateJson " [] ") == ["json_too_large"] &&
       codesOf (arrayAdapter.validateJson "{}") == ["list_type"])
  check ref "adapter verified subset validates a bare list"
    ((verifiedAdapter.validateVerified "[1,2]").toOption == some [1,2] &&
       codesOf (verifiedAdapter.validateVerified "[01]") == ["json_invalid"])

end Tests.Adapter

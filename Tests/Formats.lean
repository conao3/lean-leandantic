import Tests.Support

open Leandantic

namespace Tests.Formats

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== type shorthand, wire formats, maps, and Unicode =="
  check ref "signed integer decodes large negatives without machine overflow"
    (let n : Int := -123456789012345678901234567890
     match Codec.int.decode #[] (.str (toString n)), Codec.int.decodeStrict #[] (Codec.int.encode n) with
     | .ok a, .ok b => a == n && b == n
     | _, _ => false)
  check ref "strict int rejects strings and nonzero stored decimal exponents"
    ((Codec.int.decodeStrict #[] (.str "-2")).errors.size == 1 &&
     (Codec.int.decode #[] (.num ⟨-20, 1⟩)).errors.size == 1 &&
     (Codec.int.decode #[] (.str "--2")).errors.size == 1)
  check ref "exact decimal preserves mantissa and exponent, rejects strings"
    (let n : Lean.JsonNumber := ⟨-123456789012345678901234567890, 17⟩
     match Codec.decimal.decodeStrict #[] (Codec.decimal.encode n) with
     | .ok m => m.mantissa == n.mantissa && m.exponent == n.exponent &&
       (Codec.decimal.decode #[] (.str "-1.25")).errors.size == 1
     | .err _ => false)
  let acceptsFormat := fun {α : Type} (c : Codec α) (s : String) => (c.decodeStrict #[] (.str s)).errors.isEmpty
  check ref "date: Gregorian leap year and calendar bounds"
    (["2000-02-29", "2024-02-29", "0001-01-01"].all (acceptsFormat Codec.date) &&
     ["1900-02-29", "0000-01-01", "2024-02-30", "2024-00-01", "2024-2-01", "2024-04-31"].all
       (fun s => !acceptsFormat Codec.date s))
  check ref "time: zero-padded local time with seconds 00..59"
    (acceptsFormat Codec.time "23:59:59" && ["24:00:00", "09:60:00", "12:00:60", "1:02:03", "12:30:00Z"].all
      (fun s => !acceptsFormat Codec.time s))
  check ref "UTC timestamp requires valid date, T, and Z"
    (acceptsFormat Codec.dateTime "2024-02-29T00:00:00Z" &&
     ["2023-02-29T00:00:00Z", "2024-02-29T00:00:00", "2024-02-29T00:00:00+00:00",
      "2024-02-29T00:00:00.1Z", "2024-02-29T00:00:00ZZ"].all (fun s => !acceptsFormat Codec.dateTime s))
  check ref "UUID: canonical grouping, case-insensitive hex"
    (acceptsFormat Codec.uuid "A1234567-89ab-CDEF-0123-456789abcdef" &&
     !acceptsFormat Codec.uuid "a123456789abcdef0123456789abcdef" &&
     !acceptsFormat Codec.uuid "g1234567-89ab-cdef-0123-456789abcdef")
  check ref "email: conservative ASCII subset"
    (acceptsFormat Codec.email "alice.dev+tag@sub.example.org" &&
     ["a..b@example.org", "a@-bad.example", "a@localhost", "a@@b.c", "例@example.org"].all
       (fun s => !acceptsFormat Codec.email s))
  let roles := Codec.enumString "reader" ["writer", "reader"]
  check ref "enum: case sensitivity and deduplicated JSON Schema"
    (acceptsFormat roles "reader" && !acceptsFormat roles "Reader" &&
     roles.jsonSchema.compress == "{\"enum\":[\"reader\",\"writer\"],\"type\":\"string\"}")
  check ref "generated type shorthand: defaults, derived Repr/BEq and exact schema"
    (match ProfileWire.validateJson "{\"name\":\"A\",\"timestamp\":\"2024-01-02T03:04:05Z\"}" with
     | .ok p => p == p && !(reprStr p).isEmpty && p.offset == -1 && p.attributes.val.isEmpty &&
       p.role.val == "reader" && ProfileWire.jsonSchemaString.contains "additionalProperties"
     | .error _ => false)
  let maps := Codec.stringMap Codec.int
  check ref "maps: canonical sorted wire keys and lax decoding"
    (match maps.decode #[] (Lean.Json.mkObj [("z", .str "-2"), ("a", .num 3)]) with
     | .ok m => m.val == [("a", 3), ("z", -2)] && (maps.encode m).compress == "{\"a\":3,\"z\":-2}"
     | .err _ => false)
  check ref "maps: schema describes every value, strict rejects coercion"
    (maps.jsonSchema.compress == "{\"additionalProperties\":{\"type\":\"integer\"},\"type\":\"object\"}" &&
     (maps.decodeStrict #[] (Lean.Json.mkObj [("x", .str "2")])).errors.size == 1 &&
     (maps.decode #[] .null).errors.size == 1)
  check ref "maps: empty checked dictionary is valid; large map stays ordered"
    ((Windows.validateJson "{\"windows\":{}}").isOk &&
     let j := Lean.Json.mkObj ((List.range 1500).map fun i => ("k" ++ toString i, Lean.Json.num ⟨Int.ofNat i, 0⟩))
     match maps.decodeStrict #[] j with | .ok m => m.val.length == 1500 | .err _ => false)
  check ref "checked Window map: strict coercion and cross-field errors retain keys"
    (let r := Windows.validateJson "{\"windows\":{\"z\":{\"a\":\"1\",\"b\":3},\"a\":{\"a\":2,\"b\":2}}}"
     locsOf r == ["windows.a", "windows.z.a"] && codesOf r == ["window_order", "nat_type"])
  check ref "checked Window map: valid entries round-trip in a strict enclosing model"
    (match Windows.validateJson "{\"windows\":{\"東京\":{\"a\":1,\"b\":8},\"x\":{\"a\":0,\"b\":1}}}" with
     | .ok w => (Windows.validate w.dumpJsonValue).isOk &&
       w.windows.val.map Prod.fst == ["x", "東京"]
     | .error _ => false)
  check ref "nested options acknowledge JSON null ambiguity"
    ((NullableLayers.validateJson "{\"value\":null}").toOption.map (·.value) == some none &&
     (NullableLayers.validateJson "{\"value\":2}").toOption.map (·.value) == some (some (some 2)))
  check ref "Unicode: raw UTF-8, escaped quote, slash and controls in keys and values"
    (let v : VerifiedJson.VJson := .obj [("日本語\n鍵", .str "😀\"\\\t\r")]
     let wire := VerifiedJson.print v
     match VerifiedJson.parse wire, Lean.Json.parse wire with
     | some v', .ok j => v'.toJson.compress == v.toJson.compress && j.compress == v.toJson.compress
     | _, _ => false)

  check ref "interactive error representation still omits offending input"
    (match Window.validateJson "{\"a\":\"secret-marker-1234\",\"b\":2}" with
     | .error e => !(reprStr e).contains "secret-marker-1234" && (reprStr e).contains "nat_parsing"
     | .ok _ => false)

  check ref "quoted integer coercions enforce a redacted 4096-digit bound before conversion"
    (let digits n := String.ofList (List.replicate n '9')
     let n := Codec.maxCoercionDigits
     (Codec.nat.decode #[] (.str (digits n))).errors.isEmpty &&
       (Codec.int.decode #[] (.str ("-" ++ digits n))).errors.isEmpty &&
       let es := (Codec.nat.decode #[] (.str (digits (n + 1)))).errors ++
         (Codec.int.decode #[] (.str ("-" ++ digits (n + 1)))).errors
       es.size == 2 && es.all (·.input.isNone))

end Tests.Formats

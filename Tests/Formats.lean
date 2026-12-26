import Tests.Support

open Leandantic

namespace Tests.Formats

leandantic_model Amounts where
  prices as "pr\"ices" : List Lean.JsonNumber
  tax : Lean.JsonNumber := ⟨0, 13⟩
  note : String := "a\n\x00日本"

private def exact (a b : Lean.JsonNumber) : Bool :=
  a.mantissa == b.mantissa && a.exponent == b.exponent

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== type shorthand, wire formats, maps, and Unicode =="
  check ref "natural numbers agree across decimal scales" <|
    ([0, 1, 4, 32, 400] : List Nat).all fun scale =>
      let m := 137 * 10 ^ scale
      match Codec.nat.decode #[] (.num ⟨m, scale⟩) with
      | .ok n => n == 137 && (scale == 0 ||
        (Codec.nat.decode #[] (.num ⟨m + 1, scale⟩)).errors.size == 1)
      | .err _ => false
  check ref "signed integer decodes large negatives without machine overflow"
    (let n : Int := -123456789012345678901234567890
     match Codec.int.decode #[] (.str (toString n)), Codec.int.decodeStrict #[] (Codec.int.encode n) with
     | .ok a, .ok b => a == n && b == n
     | _, _ => false)
  check ref "signed integers agree across decimal scales" <|
    ([0, 1, 4, 32, 400] : List Nat).all fun scale => ([-137, 0, 137] : List Int).all fun n =>
      match Codec.int.decode #[] (.num ⟨n * 10 ^ scale, scale⟩) with
      | .ok k => k == n && (scale == 0 ||
        (Codec.int.decode #[] (.num ⟨n * 10 ^ scale + 1, scale⟩)).errors.toList.map (·.code) == [.intType])
      | .err _ => false
  check ref "strict int rejects strings and nonzero stored decimal exponents"
    ((Codec.int.decodeStrict #[] (.str "-2")).errors.size == 1 &&
     (Codec.int.decodeStrict #[] (.num ⟨-20, 1⟩)).errors.size == 1 &&
     (Codec.int.decode #[] (.str "--2")).errors.size == 1)
  check ref "exact decimal preserves mantissa and exponent, rejects strings"
    (let n : Lean.JsonNumber := ⟨-123456789012345678901234567890, 17⟩
     match Codec.decimal.decodeStrict #[] (Codec.decimal.encode n) with
     | .ok m => m.mantissa == n.mantissa && m.exponent == n.exponent &&
       (Codec.decimal.decode #[] (.str "-1.25")).errors.size == 1
     | .err _ => false)
  let values : List Lean.JsonNumber := [⟨-1200, 2⟩, ⟨0, 13⟩, ⟨-1, 2⟩, ⟨10, 17⟩,
    ⟨1, 400⟩, ⟨-201, 401⟩, ⟨0, 4495⟩]
  let amounts : Amounts := { prices := values }
  check ref "runtime model output preserves nested decimal scales and string escapes" <|
    amounts.dumpJson.contains "-12.00" &&
      (Amounts.validateJson amounts.dumpJson).toOption.any fun a =>
        a.prices.length == values.length && (a.prices.zip values).all (fun (x,y) => exact x y) &&
        exact a.tax amounts.tax && a.note == amounts.note
  check ref "schema preserves the scale of a zero default" <|
    match Lean.Json.parse Amounts.jsonSchemaString >>= (·.getObjVal? "properties") >>=
        (·.getObjVal? "tax") >>= (·.getObjVal? "default") with
    | .ok (.num n) => exact n amounts.tax
    | _ => false
  let decimals := TypeAdapter.ofType Lean.JsonNumber
  check ref "adapter decimal rendering respects the default exponent and digit limits" <|
    values.all fun x => (decimals.validateJson (decimals.dumpJson x)).toOption.any (exact x)
  check ref "negative decimals with exponents 17..400 round-trip within default limits" <|
    ([⟨-1, 17⟩, ⟨-10, 17⟩, ⟨-42, 200⟩, ⟨-999999999999999999, 400⟩] : List Lean.JsonNumber).all fun x =>
      (({} : JsonLimits).scan (JsonOutput.number x)).isNone &&
        (decimals.validateJson (decimals.dumpJson x)).toOption.any (exact x)
  check ref "arbitrarily large scales remain compact" <|
    decimals.dumpJson ⟨1, 1000000000000⟩ == "1e-1000000000000"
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
  check ref "email: exact 5-byte and 254-byte boundaries accepted, 4-byte and 255-byte rejected"
    (let local64 := String.ofList (List.replicate 64 'a')
     let lbl61 := String.ofList (List.replicate 61 'b')
     let email254 := s!"{local64}@{lbl61}.{lbl61}.{lbl61}.org"
     let email255 := s!"{local64}@{lbl61}.{lbl61}.{lbl61}.info"
     email254.utf8ByteSize == 254 && email255.utf8ByteSize == 255 &&
       acceptsFormat Codec.email "a@b.c" && !acceptsFormat Codec.email "a@bc" &&
       acceptsFormat Codec.email email254 && !acceptsFormat Codec.email email255)
  check ref "formats: O(1) byte-size guards reject 250k-delimiter inputs without splitting"
    (let bigHyph := String.ofList (List.replicate 250000 '-')
     let bigColon := String.ofList (List.replicate 250000 ':')
     let bigT := String.ofList (List.replicate 250000 'T')
     let bigDots := "a@" ++ String.ofList (List.replicate 250000 '.')
     !Codec.Format.date bigHyph && !Codec.Format.uuid bigHyph &&
       !Codec.Format.time bigColon && !Codec.Format.dateTime bigT &&
       !Codec.Format.email bigDots)
  let roles := Codec.enumString "reader" ["writer", "reader"]
  check ref "enum: case sensitivity and deduplicated JSON Schema"
    (acceptsFormat roles "reader" && !acceptsFormat roles "Reader" &&
     roles.jsonSchema.compress == "{\"enum\":[\"reader\",\"writer\"],\"type\":\"string\"}")
  let profileSchema := json% {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "title": "ProfileWire", "type": "object", "additionalProperties": true,
    "required": ["name", "timestamp"],
    "properties": {
      "name": {"type": "string"},
      "offset": {"type": "integer", "default": -1},
      "emails": {"type": "array", "default": [],
        "items": {"anyOf": [{"type": "string"}, {"type": "null"}]}},
      "attributes": {"type": "object", "default": {},
        "additionalProperties": {"type": "integer", "minimum": 0}},
      "timestamp": {"type": "string", "format": "date-time",
        "pattern": "^(000[1-9]|00[1-9][0-9]|0[1-9][0-9]{2}|[1-9][0-9]{3})-(0[1-9]|1[0-2])-(0[1-9]|[12][0-9]|3[01])T([01][0-9]|2[0-3]):[0-5][0-9]:[0-5][0-9]Z$"},
      "role": {"type": "string", "enum": ["reader", "writer"], "default": "reader"}
    }
  }
  check ref "generated type shorthand: defaults, derived Repr/BEq and exact schema"
    (match ProfileWire.validateJson "{\"name\":\"A\",\"timestamp\":\"2024-01-02T03:04:05Z\"}" with
     | .ok p => p == p && p != { p with offset := 0 } && !(reprStr p).isEmpty &&
       p.offset == -1 && p.emails.isEmpty && p.attributes.val.isEmpty && p.role.val == "reader" &&
       (Lean.Json.parse ProfileWire.jsonSchemaString).toOption == some profileSchema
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
  check ref "maps: malformed raw TreeMap key order is rejected with map_order"
    (let revTree := Std.TreeMap.Raw.ofList [("z", Lean.Json.num 1), ("a", Lean.Json.num 2)]
       (fun a b => (compare a b).swap)
     let dupTree := Std.TreeMap.Raw.ofList [("a", Lean.Json.num 1), ("a", Lean.Json.num 2)]
       (fun _ _ => .lt)
     let badOrder : Std.TreeMap.Raw String Lean.Json compare := ⟨⟨revTree.inner.inner⟩⟩
     let dupOrder : Std.TreeMap.Raw String Lean.Json compare := ⟨⟨dupTree.inner.inner⟩⟩
     (maps.decode #[] (.obj badOrder)).errors.toList.map (·.code) == [.mapOrder] &&
       (maps.decodeStrict #[] (.obj dupOrder)).errors.toList.map (·.code) == [.mapOrder])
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
       es.size == 2 && es.all (fun e => e.input.isNone && e.msg.contains "exceeds 4096 digits"))

  check ref "oversized non-digit strings report parse errors (not digit-limit errors) with redaction"
    (let jp := String.ofList (List.replicate 1400 'あ')
     let alpha := String.ofList (List.replicate 5000 'a')
     let es := (Codec.nat.decode #[] (.str jp)).errors ++
       (Codec.nat.decode #[] (.str alpha)).errors ++
       (Codec.int.decode #[] (.str jp)).errors ++
       (Codec.int.decode #[] (.str alpha)).errors
     es.size == 4 && es.all (fun e => e.input.isNone && !e.msg.contains "exceeds"))

  check ref "strict nat reports non-fractional scaled integer tokens accurately"
    (let es := (Codec.nat.decodeStrict #[] (.num ⟨240, 1⟩)).errors
     es.toList.map (·.msg) ==
       ["Input should be a valid natural number without a fractional part or exponent"])

  check ref "format schemas carry regex patterns aligned with year 0001..9999 and 00..59 seconds"
    (let pat := fun {α : Type} (c : Codec α) =>
       match c.jsonSchema.getObjVal? "pattern" with
       | .ok (.str s) => some s
       | _ => none
     let datePat := "(000[1-9]|00[1-9][0-9]|0[1-9][0-9]{2}|[1-9][0-9]{3})-(0[1-9]|1[0-2])-(0[1-9]|[12][0-9]|3[01])"
     let timePat := "([01][0-9]|2[0-3]):[0-5][0-9]:[0-5][0-9]"
     pat Codec.date == some ("^" ++ datePat ++ "$") &&
       pat Codec.time == some ("^" ++ timePat ++ "$") &&
       pat Codec.dateTime == some ("^" ++ datePat ++ "T" ++ timePat ++ "Z$") &&
       pat Codec.uuid == some "^[0-9a-fA-F]{8}(-[0-9a-fA-F]{4}){3}-[0-9a-fA-F]{12}$")

  check ref "quoted integer coercions accept ASCII digits only"
    ((["+5", " 5", "5 ", "٣", "1_000", "", "-", "--5"].all fun s =>
       !(Codec.nat.decode #[] (.str s)).errors.isEmpty &&
       !(Codec.int.decode #[] (.str s)).errors.isEmpty) &&
     !(Codec.nat.decode #[] (.str "-0")).errors.isEmpty &&
     !(Codec.int.decode #[] (.str "-1_000")).errors.isEmpty &&
     (match Codec.int.decode #[] (.str "-0") with | .ok n => n == 0 | .err _ => false) &&
     (match Codec.nat.decode #[] (.str "0070"), Codec.int.decode #[] (.str "-0070") with
      | .ok a, .ok b => a == 70 && b == -70
      | _, _ => false))
  check ref "wire codecs report built-in codes and uniform messages"
    (let es := (Codec.int.decode #[] .null).errors ++ (Codec.int.decode #[] (.str "x")).errors ++
       (Codec.decimal.decode #[] .null).errors ++ (maps.decode #[] .null).errors ++
       (roles.decode #[] (.str "x")).errors ++ (Codec.date.decode #[] (.str "x")).errors
     es.toList.map (·.code) ==
         [.intType, .intParsing, .decimalType, .mapType, .enum, .custom "date"] &&
       es.all fun e => e.msg.startsWith "Input should be ")

end Tests.Formats

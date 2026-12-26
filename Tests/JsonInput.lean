import Tests.Support

open Leandantic

namespace Tests.JsonInput

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== bounded JSON text, duplicate policies, and structured paths =="
  check ref "UTF-8 byte limit counts encoded bytes, not code points"
    (({ maxBytes := 5 } : JsonLimits).scan "\"日\"").isNone
  check ref "multi-byte UTF-8 and whitespace exceed byte limit with redaction"
    (let r := User.validateJsonWith { maxBytes := 4 } "\"日\""
     codesOf r == ["json_too_large"] && (errOf r).any (fun e => e.errors.all (·.input.isNone)))
  check ref "mantissa cap sums digits across decimal point, not exponent"
    (({ maxMantissaDigits := 4 } : JsonLimits).scan "-12.34e+400").isNone
  check ref "mantissa rejection takes place before parsing"
    (codesOf (User.validateJsonWith { maxMantissaDigits := 3 } "{\"age\":12.34}") == ["json_mantissa_too_large"])
  check ref "separate tokens, quoted numbers and escaped quotes do not increase mantissa count"
    (({ maxMantissaDigits := 2 } : JsonLimits).scan "[12, \"abc\\\"123.456e90000\", -10]").isNone
  check ref "leading-zero exponents evaluate numeric magnitude rather than digit count"
    ((({} : JsonLimits).scan "1e000001").isNone &&
     (({} : JsonLimits).scan "1e-000001").isNone &&
     (({} : JsonLimits).scan "1e000400").isNone &&
     (({} : JsonLimits).scan "1e000401").map (·.code) == some .jsonExponentTooLarge)
  check ref "Lean's default duplicate behavior remains last-key-wins"
    ((User.validateJson "{\"name\":\"X\",\"age\":20,\"age\":21}").toOption.map (·.age) == some 21)
  let opts : JsonInputOptions := { rejectDuplicateKeys := true }
  check ref "unique mode identifies equivalent escaped keys at nested paths"
    (let r := User.validateJsonWithOptions opts
       "{\"name\":\"X\",\"age\":20,\"extra\":[{\"日本😀\":1,\"\\u65e5\\u672c\\ud83d\\ude00\":2}]}"
     codesOf r == ["json_duplicate_key"] && locsOf r == ["extra[0].日本😀"] &&
       (errOf r).any (fun e => e.errors.all (·.input.isNone)))
  check ref "unique mode accepts repeated names in separate objects and agrees with Lean"
    (["null", "false", "-12.3e+2", "\"quote\\\"😀\"", "[{\"a\":1},{\"a\":2}]", "{\"a\":[],\"b\":{}}",
      "{\"b\":\"\\ud83d\\ude00\",\"a\":[true,0,{}]}"].all fun s =>
      match opts.parse s, Lean.Json.parse s with
      | .ok actual, .ok expected => actual.compress == expected.compress
      | _, _ => false)
  check ref "unique mode rejects malformed documents and trailing data"
    (["[1,]", "{\"a\":1,}", "{\"a\" 1}", "01", "[]0", "\"\\q\"", ""].all fun s =>
      match opts.parse s with | .error e => e.code == .jsonInvalid | .ok _ => false)
  check ref "unique mode reports syntax errors even after a duplicate key"
    (["{\"a\":1,\"a\":}", "{\"a\":1,\"a\":2", "{\"a\":1,\"a\":2} 0", "[{\"a\":1,\"a\":2},]"].all fun s =>
      match opts.parse s with | .error e => e.code == .jsonInvalid | .ok _ => false)
  check ref "unique mode keeps the earliest duplicate key in document order"
    ((match opts.parse "{\"a\":1,\"a\":{\"x\":1,\"x\":2}}" with
      | .error e => e.code == .jsonDuplicateKey && renderPath e.loc == "a"
      | .ok _ => false) &&
     (match opts.parse "{\"a\":{\"x\":1,\"x\":2},\"a\":3}" with
      | .error e => e.code == .jsonDuplicateKey && renderPath e.loc == "a.x"
      | .ok _ => false))
  let parityCorpus : List String :=
    ["", "   ", "\t\r\n null \n", "true", "false", "0", "-0", "-42", "3.1415", "-0.01e-9", "1E+12",
     "[]", "[ ]", "[1, 2, [3, []]]", "{}", "{ }", "{\"k\" : [ { \"v\" : \"\\n\\t\\/\\\"\\\\\" } ]}",
     "\"\\u0041\\ud83d\\ude00\"", "[", "{", "\"abc", "[1,", "{\"a\":", "{\"a\":1",
     "{} trailing", "[] 1", "\uFEFF{}", "\uFEFFnull", "tru", "fals", "nul", "-"]
  check ref "unique mode agrees with Lean.Json.parse across valid, malformed, and truncated inputs"
    (parityCorpus.all fun s =>
      match opts.parse s, Lean.Json.parse s with
      | .ok a, .ok b => a.compress == b.compress
      | .error e, .error _ => e.code == .jsonInvalid
      | _, _ => false)
  check ref "paths distinguish literal dots, brackets, empty keys and root"
    (renderPath #[.key "a.b"] == "[\"a.b\"]" && renderPath #[.key "a", .key "b"] == "a.b" &&
     renderPath #[.key "a[0]"] == "[\"a[0]\"]" && renderPath #[.key ""] == "[\"\"]" &&
     renderPath #[.key "<root>"] == "[\"<root>\"]")
  check ref "paths escape quote, backslash, newline, and bidi controls"
    (renderPath #[.key "\"\\"] == "[\"\\\"\\\\\"]" &&
     renderPath #[.key "a\nb"] == "[\"a\\u000ab\"]" &&
     renderPath #[.key (String.singleton (Char.ofNat 0x202e))] == "[\"\\u202e\"]")
  check ref "paths quote spaces and escape zero-width and non-BMP invisible characters"
    (renderPath #[.key " "] == "[\" \"]" &&
     renderPath #[.key "admin "] == "[\"admin \"]" &&
     renderPath #[.key "a\u00a0b"] == "[\"a\u00a0b\"]" &&
     renderPath #[.key "a\u3000b"] == "[\"a\u3000b\"]" &&
     renderPath #[.key "ad\u200bmin"] == "[\"ad\\u200bmin\"]" &&
     renderPath #[.key "a\u2060\ufeff\ufff9b"] == "[\"a\\u2060\\ufeff\\ufff9b\"]" &&
     renderPath #[.key (String.singleton (Char.ofNat 0xE0001))] == "[\"\\udb40\\udc01\"]" &&
     renderPath #[.key (String.singleton (Char.ofNat 0xE007F))] == "[\"\\udb40\\udc7f\"]")
  check ref "JSON Pointer follows RFC 6901"
    (renderPointer #[] == "" && renderPointer #[.key ""] == "/" &&
     renderPointer #[.key "m~n", .key "a/b", .index 0] == "/m~0n/a~1b/0")
  let keys := (Array.range 25000).map (fun i => toString (10000 + i))
  let map := Codec.stringMap Codec.nat
  let j := Lean.Json.mkObj ((keys.map (fun k => (k, Lean.Json.str "bad"))).toList)
  check ref "large bad map keeps every error in ascending key order"
    (match map.decode #[] j with
     | .err es => es.map (fun e => renderPath e.loc) == keys && es.all (fun e => e.code == .natParsing)
     | .ok _ => false)
  let j := Lean.Json.mkObj ((keys.map (fun k => (k, Lean.Json.num 1))).toList)
  check ref "large good map keeps every value in ascending key order"
    (match map.decodeStrict #[] j with
     | .ok m => m.val.toArray.map Prod.fst == keys && m.val.all (fun kv => kv.2 == 1)
     | .err _ => false)

end Tests.JsonInput

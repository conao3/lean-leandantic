import Tests.Support

open Leandantic

namespace Tests.Verified

private def exactNumber (n : Lean.JsonNumber) : Option Lean.Json → Bool
  | some (.num parsed) => parsed.mantissa == n.mantissa && parsed.exponent == n.exponent
  | _ => false

private def roundTripNumber (n : Lean.JsonNumber) (wire : String) : Bool :=
  let v := VerifiedJson.VJson.ofNumber n
  v.isSupported && VerifiedJson.print v == wire &&
    exactNumber n (VerifiedJson.parseJson wire) && exactNumber n (Lean.Json.parse wire).toOption

def run (ref : IO.Ref Stats) : IO Unit := do
  IO.println "== verified JSON string round-trip subset =="
  let samplePerson : Person :=
    { name := "Alice \"A\"\n\\tab\t1", age := ⟨29, by decide⟩, email := some "a@b.c", admin := true }
  let printed := VerifiedJson.print samplePerson.toVJson
  check ref "verified json: parse (print v) = some v with escapes"
    (match VerifiedJson.parse printed with
      | some v => v.toJson.compress == samplePerson.toVJson.toJson.compress
      | none => false)
  check ref "verified json: validateVerified round-trips Person"
    (match VerifiedJson.validateVerified (α := Person) printed with
      | .ok p => p.dumpJson == samplePerson.dumpJson
      | .error _ => false)
  check ref "verified json: Lean.Json.parse agrees with verified printer"
    (match Person.validateJson printed with
      | .ok p => p.dumpJson == samplePerson.dumpJson
      | .error _ => false)
  check ref "verified json: rejects leading-zero numbers (01, 00, object/array)"
    ((VerifiedJson.parse "01").isNone &&
     (VerifiedJson.parse "00").isNone &&
     (VerifiedJson.parse "[01]").isNone &&
     (VerifiedJson.parse "{\"x\":01}").isNone &&
     match VerifiedJson.validateVerified (α := Person) "{\"name\":\"Ada\",\"age\":01}" with
     | .error e => e.errors.toList.map (·.code.toString) == ["json_invalid"]
     | .ok _ => false)
  check ref "verified json: exact signed integer boundaries and large mantissas"
    (roundTripNumber ⟨-1, 0⟩ "-1" && roundTripNumber ⟨0, 0⟩ "0" &&
      roundTripNumber ⟨-123456789012345678901234567890, 0⟩ "-123456789012345678901234567890")
  check ref "verified json: exact signed decimals and zero with a scale"
    (roundTripNumber ⟨-123400, 4⟩ "-123400e-4" && roundTripNumber ⟨10, 1⟩ "10e-1" &&
      roundTripNumber ⟨0, 3⟩ "0e-3" && roundTripNumber ⟨0, 13⟩ "0e-13")
  check ref "verified json: huge scales stay compact"
    (roundTripNumber ⟨1, 100000000000000000000⟩ "1e-100000000000000000000")
  check ref "verified json: fixed-point input preserves fractional zeros and negative signs"
    (exactNumber ⟨-100, 4⟩ (VerifiedJson.parseJson "-0.0100") &&
      exactNumber ⟨123400, 4⟩ (VerifiedJson.parseJson "12.3400") &&
      exactNumber ⟨-123400, 4⟩ (VerifiedJson.parseJson "-12.3400") &&
      exactNumber ⟨0, 2⟩ (VerifiedJson.parseJson "0.00"))
  check ref "verified json: numeric tokens stop at container boundaries"
    (match VerifiedJson.parse "[1,-2,-0.50,{\"x\":-300e-2}]" with
      | some (.arr [.nat 1, .neg 1, .decimal (-50) 1, .obj [("x", .decimal (-300) 1)]]) => true
      | _ => false)
  check ref "verified json: rejects malformed numeric tokens"
    (["-", "--1", "+1", "-01", "-01.2", "00.1", ".1", "-.1", "1.", "1..2",
      "1e", "1e-", "-2e--1", "[1e-]", "{\"n\":-1.}"].all fun s => (VerifiedJson.parse s).isNone)
  check ref "verified json: excludes negative zero and noncanonical exponent forms"
    (["-0", "-0.00", "-0e-2", "1e-0", "1e-01", "1e2", "1e+2", "1E-2", "1.1e-2"].all
      fun s => (VerifiedJson.parse s).isNone)
  check ref "verified json: rejects raw control characters in string values"
    ((VerifiedJson.parse "\"a\tb\"").isNone &&
     (VerifiedJson.parse "\"a\nb\"").isNone &&
     (VerifiedJson.parse "\"a\rb\"").isNone &&
     (VerifiedJson.parse s!"\"a{Char.ofNat 0}b\"").isNone &&
     match VerifiedJson.validateVerified (α := Person) "{\"name\":\"Ada\tLovelace\",\"age\":36}" with
     | .error e => e.errors.toList.map (·.code.toString) == ["json_invalid"]
     | .ok _ => false)
  check ref "verified json: rejects raw control characters in object keys"
    ((VerifiedJson.parse "{\"a\tb\":1}").isNone &&
     (VerifiedJson.parse "{\"a\nb\":1}").isNone &&
     (VerifiedJson.parse "{\"a\rb\":1}").isNone)
  check ref "verified json: accepts valid 0, multi-digit nats, and escaped controls in keys/values"
    ((match VerifiedJson.parse "0" with | some (.nat 0) => true | _ => false) &&
     (match VerifiedJson.parse "10" with | some (.nat 10) => true | _ => false) &&
     (match VerifiedJson.parse "{\"a\\tb\":0,\"c\\nd\":\"x\\ry\"}" with
       | some (.obj [("a\tb", .nat 0), ("c\nd", .str "x\ry")]) => true
       | _ => false) &&
     match VerifiedJson.validateVerified (α := Person) "{\"name\":\"Ada\\tLovelace\",\"age\":20}" with
     | .ok p => p.name == "Ada\tLovelace" && p.age.val == 20
     | .error _ => false)

  IO.println "== composed constraints and checked containers =="
  check ref "checked defaults on missing fields"
    ((BoundedEndpoint.validateJson "{}").toOption.map (fun e => e.port.val.val) == some 443)
  check ref "lower and upper port limits"
    (codesOf (BoundedEndpoint.validateJson "{\"port\":0}") == ["greater_than_equal"] &&
     codesOf (BoundedEndpoint.validateJson "{\"port\":65536}") == ["less_than_equal"])
  check ref "reverse and forward string bounds"
    ((((Codec.string.minLength 1).maxLength 30).decode #[] (.str "")).errors.size == 1)
  check ref "forward and reverse nat bounds" (
    ((Codec.nat.atMost 4 |>.atLeast 2).decodeStrict #[] (.str "3")).errors.size == 1 &&
    ((Codec.nat.atMost 4 |>.atLeast 2).decode #[] (.str "3")).errors.size == 0)
  check ref "bounded schema keeps both keywords"
    (((Codec.nat.atLeast 1).atMost 65535).jsonSchema.compress == "{\"maximum\":65535,\"minimum\":1,\"type\":\"integer\"}" &&
     ((Codec.string.maxLength 30).minLength 1).jsonSchema.compress == "{\"maxLength\":30,\"minLength\":1,\"type\":\"string\"}")
  check ref "nested model defaults and null option" ((Schedule.validateJson "{\"backup\":null}").isOk)
  check ref "nested cross-field errors retain list and optional paths"
    (let r := Schedule.validateJson "{\"entries\":[{\"check_in\":10,\"check_out\":5,\"guests\":1}],\"backup\":{\"check_in\":2,\"check_out\":2,\"guests\":1}}"
     locsOf r == ["entries[0]", "backup"] && codesOf r == ["invalid_range", "invalid_range"])
  check ref "strict checked nested elements reject coercion"
    (locsOf (Schedule.validateJson "{\"entries\":[{\"check_in\":\"2\",\"check_out\":5,\"guests\":1}]}") == ["entries[0].check_in"])

end Tests.Verified

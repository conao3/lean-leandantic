import Examples

/-! Executable test suite: `lake test` (runs the `tests` executable). -/

open Leandantic

structure Stats where
  passed : Nat := 0
  failed : Nat := 0

def check (ref : IO.Ref Stats) (name : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if cond then
    ref.modify fun s => { s with passed := s.passed + 1 }
    IO.println s!"  PASS  {name}"
  else
    ref.modify fun s => { s with failed := s.failed + 1 }
    IO.println s!"  FAIL  {name}{if detail.isEmpty then "" else "\n        " ++ detail}"

def okUser : Except ValidationError User → Option User
  | .ok u => some u
  | .error _ => none

def errOf : Except ValidationError α → Option ValidationError
  | .ok _ => none
  | .error e => some e

def showResult [ToString α] : Except ValidationError α → String
  | .ok a => s!"ok: {a}"
  | .error e => s!"error: {e}"

def codesOf (r : Except ValidationError α) : List String :=
  match r with
  | .ok _ => []
  | .error e => e.codes.map toString

def locsOf (r : Except ValidationError α) : List String :=
  match r with
  | .ok _ => []
  | .error e => e.locs

def main : IO UInt32 := do
  let ref ← IO.mkRef ({} : Stats)

  IO.println "== success =="
  let r := User.validateJson "{\"name\": \"Alice\", \"age\": \"24\", \"role\": \"owner\"}"
  IO.println s!"  {showResult r}"
  match okUser r with
  | some u =>
    check ref "name is Alice" (u.name == "Alice")
    check ref "age \"24\" coerced to 24" (u.age == 24)
    check ref "admin defaults to false" (u.admin == false)
    check ref "unknown key `role` stripped on dump" (u.dumpJson == "{\"admin\":false,\"age\":24,\"name\":\"Alice\"}")
      u.dumpJson
    IO.println s!"  dumpJson: {u.dumpJson}"
  | none => check ref "valid user accepted" false (showResult r)
  let r2 := User.validateJson "{\"name\":\"Bob\",\"age\":30,\"admin\":true}"
  check ref "numeric age and explicit admin" ((okUser r2).map (fun u => (u.age, u.admin)) == some (30, true))
  let r3 := User.validateJson "{\"name\":\"Eve\",\"age\":18.0,\"admin\":\"true\"}"
  check ref "boundary 18, number 18.0, string \"true\"" ((okUser r3).map (fun u => (u.age, u.admin)) == some (18, true))
    (showResult r3)

  IO.println "== multiple errors (aggregated) =="
  let e1 := User.validateJson "{\"name\": 42, \"age\": 17, \"admin\": \"yes\"}"
  IO.println s!"  {showResult e1}"
  check ref "three errors, all reported" (codesOf e1 == ["string_type", "greater_than_equal", "bool_parsing"])
    (toString (codesOf e1))
  check ref "error paths" (locsOf e1 == ["name", "age", "admin"]) (toString (locsOf e1))
  let e2 := User.validateJson "{}"
  check ref "missing name and age (admin has a default)" (codesOf e2 == ["missing", "missing"] &&
    locsOf e2 == ["name", "age"]) (showResult e2)
  match errOf e1 with
  | some e =>
    let js := (e.toJson (withInput := true)).compress
    IO.println s!"  errors as JSON: {js}"
    check ref "structured error JSON (input opt-in)" (js.startsWith "[{\"code\":\"string_type\",\"input\":42,\"loc\":[\"name\"]") js
  | none => check ref "errors produced" false

  IO.println "== invalid inputs =="
  check ref "not JSON -> json_invalid" (codesOf (User.validateJson "{name: Alice") == ["json_invalid"])
  check ref "array -> model_type" (codesOf (User.validateJson "[1, 2]") == ["model_type"])
  check ref "null -> model_type" (codesOf (User.validateJson "null") == ["model_type"])
  check ref "age \"abc\" -> nat_parsing" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":\"abc\"}") == ["nat_parsing"])
  check ref "age \"17\" -> greater_than_equal" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":\"17\"}") == ["greater_than_equal"])
  check ref "age -5 -> nat_type" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":-5}") == ["nat_type"])
  check ref "age 24.5 -> nat_type" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":24.5}") == ["nat_type"])
  check ref "age true -> nat_type" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":true}") == ["nat_type"])
  check ref "admin 1 -> bool_type" (codesOf (User.validateJson "{\"name\":\"A\",\"age\":20,\"admin\":1}") == ["bool_type"])

  IO.println "== round trips =="
  let users : List User := [
    { name := "Alice", age := 24, age_ge := by decide, admin := false },
    { name := "Bob \"the builder\" é", age := 18, age_ge := by decide, admin := true },
    { name := "", age := 1000000, age_ge := by decide, admin := false }]
  for u in users do
    check ref s!"Json value round trip {u}" (okUser (User.validate u.dumpJsonValue) == some u)
    check ref s!"string round trip {u.dumpJson}" (okUser (User.validateJson u.dumpJson) == some u)
    -- also through the pretty printer
    check ref s!"pretty string round trip" (okUser (User.validateJson u.dumpJsonValue.pretty) == some u)
  -- validate -> dump -> validate is stable for messy input
  match User.validateJson "{\"age\":\"40\",\"name\":\"Zed\",\"x\":[1,2,3]}" with
  | .ok u => check ref "messy input -> dump -> validate gives the same user" (okUser (User.validateJson u.dumpJson) == some u)
  | .error e => check ref "messy input accepted" false (toString e)

  IO.println "== nested model (Team) =="
  let good := "{\"name\":\"core\",\"members\":[{\"name\":\"Alice\",\"age\":\"24\"},{\"name\":\"Bob\",\"age\":30,\"admin\":true}],\"tags\":[\"lean\"]}"
  match Team.validateJson good with
  | .ok team =>
    check ref "team with two members" (team.members.length == 2 && team.description == none)
    IO.println s!"  dumpJson: {team.dumpJson}"
    check ref "team string round trip" ((match Team.validateJson team.dumpJson with
      | .ok t2 => t2 == team | .error _ => false))
    check ref "team Json value round trip" ((match Team.validate team.dumpJsonValue with
      | .ok t2 => t2 == team | .error _ => false))
  | .error e => check ref "valid team accepted" false (toString e)
  let bad := "{\"name\":\"\",\"members\":[{\"name\":\"Alice\",\"age\":24},{\"name\":7,\"age\":\"12\"},3],\"tags\":[\"ok\",false],\"description\":5}"
  let rb := Team.validateJson bad
  IO.println s!"  {showResult (rb.map (fun _ => "team"))}"
  check ref "nested error codes" (codesOf rb == ["string_too_short", "string_type", "greater_than_equal",
      "model_type", "string_type", "string_type"]) (toString (codesOf rb))
  check ref "nested error paths" (locsOf rb == ["name", "members[1].name", "members[1].age", "members[2]",
      "tags[1]", "description"]) (toString (locsOf rb))
  check ref "description null is none" ((match Team.validateJson "{\"name\":\"x\",\"members\":[],\"description\":null}" with
      | .ok tm => tm.description == none | .error _ => false))

  IO.println "== leandantic_model DSL (Person, Shop.Item, Shop.Order) =="
  match Person.validateJson "{\"name\":\"Ann\",\"age\":\"30\",\"extra\":1}" with
  | .ok p =>
    check ref "dsl: valid person, age coerced" (p.name == "Ann" && p.age.val == 30)
    check ref "dsl: omitted admin -> false, email -> none" (p.admin == false && p.email == none)
    check ref "dsl: dump strips unknown key" (p.dumpJson == "{\"admin\":false,\"age\":30,\"email\":null,\"name\":\"Ann\"}") p.dumpJson
    check ref "dsl: string round trip" ((match Person.validateJson p.dumpJson with
      | .ok q => q.dumpJson == p.dumpJson | .error _ => false))
  | .error e => check ref "dsl: valid person accepted" false (toString e)
  let pe := Person.validateJson "{\"name\":1,\"age\":\"17\",\"email\":true,\"admin\":\"x\"}"
  check ref "dsl: four errors collected" (codesOf pe == ["string_type", "greater_than_equal", "string_type", "bool_parsing"])
    (toString (codesOf pe))
  check ref "dsl: error paths" (locsOf pe == ["name", "age", "email", "admin"]) (toString (locsOf pe))
  let pm := Person.validateJson "{}"
  check ref "dsl: only required fields missing" (codesOf pm == ["missing", "missing"] && locsOf pm == ["name", "age"])
    (showResult (pm.map (fun _ => "person")))
  check ref "dsl: error title is model name" ((errOf pm).map (·.title) == some "Person")
  check ref "dsl: direct construction with defaults round trips"
    ((match Person.validate Person.sample.dumpJsonValue with
      | .ok q => q.dumpJson == Person.sample.dumpJson | .error _ => false))
  let good := "{\"id\":7,\"buyer\":{\"name\":\"Bo\",\"age\":40},\"items\":[{\"sku\":\"A1\",\"qty\":\"3\"},{\"sku\":\"B2\",\"qty\":100,\"tags\":[\"x\"]}]}"
  match Shop.Order.validateJson good with
  | .ok o =>
    check ref "dsl: namespaced nested order" (o.id == 7 && o.buyer.age.val == 40 && o.items.length == 2 && o.note == none)
    check ref "dsl: nested defaults" (o.items.map (·.tags) == [[], ["x"]] && o.buyer.admin == false)
    IO.println s!"  dumpJson: {o.dumpJson}"
    check ref "dsl: order string round trip" ((match Shop.Order.validateJson o.dumpJson with
      | .ok o2 => o2.dumpJson == o.dumpJson | .error _ => false))
    check ref "dsl: order Json value round trip" ((match Shop.Order.validate o.dumpJsonValue with
      | .ok o2 => o2.dumpJson == o.dumpJson | .error _ => false))
  | .error e => check ref "dsl: valid order accepted" false (toString e)
  let bad := "{\"id\":\"x\",\"buyer\":{\"name\":\"B\",\"age\":3},\"items\":[{\"sku\":\"\",\"qty\":500},{\"qty\":1},4],\"note\":2}"
  let ob := Shop.Order.validateJson bad
  IO.println s!"  {showResult (ob.map (fun _ => "order"))}"
  check ref "dsl: nested error paths" (locsOf ob == ["id", "buyer.age", "items[0].sku", "items[0].qty",
      "items[1].sku", "items[2]", "note"]) (toString (locsOf ob))
  check ref "dsl: nested error codes" ((codesOf ob).take 3 == ["nat_parsing", "greater_than_equal", "string_too_short"] &&
      (codesOf ob).drop 4 == ["missing", "model_type", "string_type"]) (toString (codesOf ob))
  check ref "dsl: order title" ((errOf ob).map (·.title) == some "Order")

  IO.println "== input protection: inputs are opt-in =="
  match errOf e1 with
  | some e =>
    let s := toString e
    check ref "default report hides inputs" ((s.splitOn "input=").length == 1) s
    check ref "render (withInput := true) shows inputs"
      (((e.render (withInput := true)).splitOn "input=42").length == 2)
    let dj := e.toJson.compress
    check ref "default toJson hides inputs" ((dj.splitOn "\"input\"").length == 1) dj
    check ref "default toJson keeps loc/code/msg"
      (dj.startsWith "[{\"code\":\"string_type\",\"loc\":[\"name\"],\"msg\":") dj
  | none => check ref "errors produced" false
  let sec := User.validateJson "{\"name\": \"hunter2-secret\", \"age\": oops"
  check ref "syntax error: json_invalid at root, raw input not echoed"
    (codesOf sec == ["json_invalid"] && locsOf sec == ["<root>"] && (match errOf sec with
      | some e => ((toString e).splitOn "hunter2").length == 1 &&
          ((e.toJson (withInput := true)).compress.splitOn "hunter2").length == 1
      | none => false)) (showResult (sec.map (fun _ => "user")))

  IO.println "== input protection: limits before Json.parse =="
  let deep (n : Nat) : String := "{\"name\":\"A\",\"age\":20,\"x\":" ++
    String.join (List.replicate n "[") ++ String.join (List.replicate n "]") ++ "}"
  check ref "nesting depth 100 accepted" (okUser (User.validateJson (deep 100))).isSome
  let dd := User.validateJson (deep 100000)
  check ref "nesting depth 100000 -> json_too_deep at root" (codesOf dd == ["json_too_deep"] && locsOf dd == ["<root>"])
    (showResult (dd.map (fun _ => "user")))
  check ref "exponent 1e999999999 -> json_exponent_too_large"
    (codesOf (User.validateJson "{\"name\":\"A\",\"age\":1e999999999}") == ["json_exponent_too_large"])
  check ref "exponent 1E-999999999 -> json_exponent_too_large"
    (codesOf (User.validateJson "{\"name\":\"A\",\"age\":1E-999999999}") == ["json_exponent_too_large"])
  check ref "ordinary scientific notation 2.4e1, 1E+2, 5e-0 still works"
    ((okUser (User.validateJson "{\"name\":\"A\",\"age\":2.4e1}")).map (·.age) == some 24 &&
     (okUser (User.validateJson "{\"name\":\"A\",\"age\":1E+2}")).map (·.age) == some 100 &&
     (okUser (User.validateJson "{\"name\":\"A\",\"age\":20e-0,\"admin\":false}")).map (·.age) == some 20)
  check ref "brackets, 1e9999999 and escaped quotes inside strings are not counted"
    ((okUser (User.validateJson "{\"name\":\"a\\\"1e9999999 [[[[{{\\\\\",\"age\":20}")).map (·.name) ==
      some "a\"1e9999999 [[[[{{\\")
  check ref "custom limits via validateJsonWith"
    (codesOf (User.validateJsonWith { maxDepth := 2 } "{\"name\":\"A\",\"age\":20,\"x\":[[1]]}") == ["json_too_deep"] &&
     codesOf (User.validateJsonWith { maxExponent := 1 } "{\"name\":\"A\",\"age\":2e2}") == ["json_exponent_too_large"])

  IO.println "== input protection: Codec.nat on direct Json values =="
  check ref "nat: 1 * 10^-(10^12) rejected as fractional without computing 10^e"
    (match Codec.nat.decode #[] (.num ⟨1, 1000000000000⟩) with
      | .err es => es.toList.map (·.code) == [ErrorCode.natType] | .ok _ => false)
  check ref "nat: zero mantissa with huge exponent is 0"
    (match Codec.nat.decode #[] (.num ⟨0, 1000000000000⟩) with | .ok n => n == 0 | .err _ => false)
  check ref "nat: 2400 * 10^-2 is 24, 2401 * 10^-2 fractional"
    ((match Codec.nat.decode #[] (.num ⟨2400, 2⟩) with | .ok n => n == 24 | .err _ => false) &&
     (match Codec.nat.decode #[] (.num ⟨2401, 2⟩) with | .ok _ => false | .err _ => true))

  IO.println "== long lists (tail-recursive decoder) =="
  let n := 200000
  match (Codec.list Codec.nat).decode #[] (.arr (Array.replicate n (Lean.Json.str "x"))) with
  | .err es =>
    let firstLoc := es[0]?.map (fun d => renderPath d.loc)
    let lastLoc := es.back?.map (fun d => renderPath d.loc)
    check ref "long list: every error kept, in index order"
      (es.size == n && firstLoc == some "[0]" && lastLoc == some s!"[{n - 1}]")
  | .ok _ => check ref "long bad list rejected" false
  let good : Lean.Json := .arr ((Array.range n).map (fun i => .num (Lean.JsonNumber.fromNat i)))
  check ref "long list: values decoded in order"
    (match (Codec.list Codec.nat).decode #[] good with
      | .ok l => l.length == n && l.head? == some 0 && l.getLast? == some (n - 1) | .err _ => false)

  IO.println "== aliases (Account) =="
  match Account.validateJson "{\"first_name\":\"Ada\",\"last_name\":\"Lovelace\",\"age_years\":\"36\",\"extra\":1}" with
  | .ok a =>
    check ref "alias: decoded fields from aliased JSON keys"
      (a.firstName.val == "Ada" && a.lastName.val == "Lovelace" && a.age.val == 36 && a.active == true && a.nickname == none)
    check ref "alias: dumpJson emits aliased keys and strips unknown key"
      (a.dumpJson == "{\"age_years\":36,\"first_name\":\"Ada\",\"is_active\":true,\"last_name\":\"Lovelace\",\"nick_name\":null}")
    check ref "alias: string round trip"
      (match Account.validateJson a.dumpJson with | .ok a' => a'.dumpJson == a.dumpJson | .error _ => false)
  | .error e =>
    IO.println s!"  unexpected error: {e}"
    check ref "alias: valid account accepted" false
  match Account.validateJson "{\"firstName\":\"Ada\",\"last_name\":\"\",\"age_years\":12}" with
  | .error e =>
    check ref "alias: Lean field name does not match aliased key; error paths use wire aliases"
      (e.errors.toList.map (fun d => renderPath d.loc) == ["first_name", "last_name", "age_years"] &&
       e.errors.toList.map (·.code.toString) == ["missing", "string_too_short", "greater_than_equal"])
  | .ok _ => check ref "alias: invalid account rejected" false

  IO.println "== opt-in strict mode and extra := .forbid (StrictConfig) =="
  match StrictConfig.validateJson "{\"listen_port\":8080,\"host\":\"localhost\"}" with
  | .ok cfg =>
    check ref "strict: exact int and default bool accepted"
      (cfg.port.val == 8080 && cfg.debug == false && cfg.host.val == "localhost")
    check ref "strict: string round trip"
      (match StrictConfig.validateJson cfg.dumpJson with | .ok c' => c'.dumpJson == cfg.dumpJson | .error _ => false)
  | .error e =>
    IO.println s!"  unexpected error: {e}"
    check ref "strict: valid config accepted" false
  check ref "strict: stringified nat rejected with nat_type"
    (codesOf (StrictConfig.validateJson "{\"listen_port\":\"8080\",\"host\":\"localhost\"}") == ["nat_type"])
  check ref "strict: float-formatted 8080.0 rejected with nat_type"
    (codesOf (StrictConfig.validateJson "{\"listen_port\":8080.0,\"host\":\"localhost\"}") == ["nat_type"])
  check ref "strict: stringified bool rejected with bool_type"
    (codesOf (StrictConfig.validateJson "{\"listen_port\":8080,\"debug_mode\":\"true\",\"host\":\"localhost\"}") == ["bool_type"])
  match StrictConfig.validateJson "{\"listen_port\":8080,\"host\":\"localhost\",\"unknown_key\":123}" with
  | .error e =>
    check ref "extra := .forbid: unknown key rejected with extra_forbidden at key path"
      (e.errors.toList.map (fun d => renderPath d.loc) == ["unknown_key"] &&
       e.errors.toList.map (·.code.toString) == ["extra_forbidden"])
  | .ok _ => check ref "extra := .forbid: unknown key rejected" false
  match StrictConfig.validateJson "{\"listen_port\":\"8080\",\"host\":\"\",\"rogue\":1}" with
  | .error e =>
    check ref "extra := .forbid: aggregates field errors and extra_forbidden together"
      (e.errors.toList.map (·.code.toString) == ["nat_type", "string_too_short", "extra_forbidden"])
  | .ok _ => check ref "extra := .forbid: combined errors rejected" false

  IO.println "== cross-field validation (Booking) =="
  match Booking.validateJson "{\"check_in\":10,\"check_out\":15,\"guests\":2}" with
  | .ok b =>
    check ref "cross-field: valid range accepted"
      (b.checkIn == 10 && b.checkOut == 15 && b.guests.val == 2 && b.note == none)
    check ref "cross-field: valid booking round trips"
      (match Booking.validateJson b.dumpJson with | .ok b' => b'.dumpJson == b.dumpJson | .error _ => false)
  | .error e =>
    IO.println s!"  unexpected error: {e}"
    check ref "cross-field: valid booking accepted" false
  match Booking.validateJson "{\"check_in\":15,\"check_out\":10,\"guests\":2}" with
  | .error e =>
    check ref "cross-field: invalid range rejected with custom code at root"
      (e.errors.toList.map (·.code.toString) == ["invalid_range"] &&
       e.errors.toList.map (fun d => renderPath d.loc) == ["<root>"])
  | .ok _ => check ref "cross-field: invalid range rejected" false
  match Booking.validateJson "{\"check_in\":10,\"check_out\":10,\"guests\":0,\"extra\":1}" with
  | .error e =>
    check ref "cross-field: field and extra errors reported when field decoding fails"
      (e.errors.toList.map (·.code.toString) == ["greater_than_equal", "extra_forbidden"])
  | .ok _ => check ref "cross-field: invalid guests + extra rejected" false

  IO.println "== JSON Schema generation =="
  let resSchema := Reservation.jsonSchema
  let jEq (r : Except String Lean.Json) (expected : Lean.Json) : Bool :=
    match r with | .ok j => j.compress == expected.compress | .error _ => false
  check ref "schema: Draft 2020-12 $schema, title, type=object, additionalProperties=false"
    (jEq (resSchema.getObjVal? "$schema") (.str JsonSchema.draft202012) &&
     jEq (resSchema.getObjVal? "title") (.str "Reservation") &&
     jEq (resSchema.getObjVal? "type") (.str "object") &&
     jEq (resSchema.getObjVal? "additionalProperties") (.bool false))
  check ref "schema: required includes aliased required keys and excludes defaulted tags"
    (jEq (resSchema.getObjVal? "required")
      (.arr #[.str "reservation_id", .str "account", .str "config", .str "items"]))
  let resProps := resSchema.getObjVal? "properties"
  check ref "schema: aliased property reservation_id has integer + minimum 1"
    (jEq (resProps.bind (·.getObjVal? "reservation_id"))
      (Lean.Json.mkObj [("type", .str "integer"), ("minimum", .num (Lean.JsonNumber.fromNat 1))]))
  check ref "schema: defaulted tags property has array type + default []"
    (jEq ((resProps.bind (·.getObjVal? "tags")).bind (·.getObjVal? "default")) (.arr #[]))
  check ref "schema: nested account property is an object with aliased first_name minLength 1"
    (jEq (((resProps.bind (·.getObjVal? "account")).bind (·.getObjVal? "properties")).bind (·.getObjVal? "first_name"))
      (Lean.Json.mkObj [("type", .str "string"), ("minLength", .num (Lean.JsonNumber.fromNat 1))]))
  check ref "schema: nested config property has additionalProperties=false and maximum 65535 on listen_port"
    (jEq ((resProps.bind (·.getObjVal? "config")).bind (·.getObjVal? "additionalProperties")) (.bool false) &&
     jEq ((((resProps.bind (·.getObjVal? "config")).bind (·.getObjVal? "properties")).bind (·.getObjVal? "listen_port")).bind (·.getObjVal? "maximum"))
       (.num (Lean.JsonNumber.fromNat 65535)))
  check ref "schema: nested items array has Item object schema"
    (jEq (((resProps.bind (·.getObjVal? "items")).bind (·.getObjVal? "items")).bind (·.getObjVal? "title"))
      (.str "Item"))
  check ref "schema: default extra := .ignore sets additionalProperties=true"
    (jEq (Account.jsonSchema.getObjVal? "additionalProperties") (.bool true))

  IO.println "== strict propagation through nested Codec.model =="
  check ref "lax leaf accepts coerced primitives outside strict context"
    (match LaxLeaf.validateJson "{\"n\":\"5\",\"flag\":\"false\"}" with
      | .ok l => l.n == 5 && l.flag == false
      | .error _ => false)
  check ref "strict outer rejects coerced primitives inside nested lax model at exact wire paths"
    (match StrictEnvelope.validateJson "{\"item\":{\"n\":\"5\",\"flag\":\"false\"}}" with
      | .error e =>
        e.errors.toList.map (fun d => renderPath d.loc) == ["item.n", "item.flag"] &&
        e.errors.toList.map (·.code.toString) == ["nat_type", "bool_type"]
      | .ok _ => false)
  check ref "strict outer accepts valid nested primitives and preserves inner extra := .ignore"
    (match StrictEnvelope.validateJson "{\"item\":{\"n\":5,\"flag\":false,\"extra_ok\":123}}" with
      | .ok env => env.item.n == 5 && env.item.flag == false && env.items.isEmpty && env.optItem.isNone
      | .error _ => false)
  check ref "strict outer propagates strictness through Codec.list (Codec.model ...)"
    (match StrictEnvelope.validateJson
        "{\"item\":{\"n\":1,\"flag\":true},\"items\":[{\"n\":2,\"flag\":false},{\"n\":\"3\",\"flag\":\"true\"}]}" with
      | .error e =>
        e.errors.toList.map (fun d => renderPath d.loc) == ["items[1].n", "items[1].flag"] &&
        e.errors.toList.map (·.code.toString) == ["nat_type", "bool_type"]
      | .ok _ => false)
  check ref "strict outer propagates strictness through aliased Codec.option (Codec.model ...) and inner aliases"
    (match StrictEnvelope.validateJson
        "{\"item\":{\"n\":1,\"flag\":true},\"opt_item\":{\"item_count\":\"7\",\"is_enabled\":\"false\"}}" with
      | .error e =>
        e.errors.toList.map (fun d => renderPath d.loc) == ["opt_item.item_count", "opt_item.is_enabled"] &&
        e.errors.toList.map (·.code.toString) == ["nat_type", "bool_type"]
      | .ok _ => false)
  check ref "strict outer preserves inner extra := .forbid on nested aliased model"
    (match StrictEnvelope.validateJson
        "{\"item\":{\"n\":1,\"flag\":true},\"opt_item\":{\"item_count\":7,\"is_enabled\":false,\"rogue\":1}}" with
      | .error e =>
        e.errors.toList.map (fun d => renderPath d.loc) == ["opt_item.rogue"] &&
        e.errors.toList.map (·.code.toString) == ["extra_forbidden"]
      | .ok _ => false)
  check ref "strict outer accepts valid nested option and list models and round-trips"
    (match StrictEnvelope.validateJson
        "{\"item\":{\"n\":1,\"flag\":true},\"items\":[{\"n\":2,\"flag\":false}],\"opt_item\":{\"item_count\":7,\"is_enabled\":true}}" with
      | .ok env =>
        match StrictEnvelope.validate env.dumpJsonValue with
        | .ok env' => env'.dumpJson == env.dumpJson
        | .error _ => false
      | .error _ => false)
  check ref "strict nested Booking rejects coerced primitives, preserves extra := .forbid and where checks"
    (let strictBooking := (Codec.model Booking).strict
     let badCoerce := match Lean.Json.parse "{\"check_in\":\"10\",\"check_out\":15,\"guests\":2}" with
       | .ok j => match (strictBooking.decode #[] j).toExcept "Booking" with
         | .error e => e.errors.toList.map (fun d => renderPath d.loc) == ["check_in"] &&
                       e.errors.toList.map (·.code.toString) == ["nat_type"]
         | .ok _ => false
       | .error _ => false
     let badCheck := match Lean.Json.parse "{\"check_in\":15,\"check_out\":10,\"guests\":2}" with
       | .ok j => match (strictBooking.decode #[] j).toExcept "Booking" with
         | .error e => e.errors.toList.map (·.code.toString) == ["invalid_range"]
         | .ok _ => false
       | .error _ => false
     let badExtra := match Lean.Json.parse "{\"check_in\":10,\"check_out\":15,\"guests\":2,\"x\":1}" with
       | .ok j => match (strictBooking.decode #[] j).toExcept "Booking" with
         | .error e => e.errors.toList.map (fun d => renderPath d.loc) == ["x"] &&
                       e.errors.toList.map (·.code.toString) == ["extra_forbidden"]
         | .ok _ => false
       | .error _ => false
     badCoerce && badCheck && badExtra)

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
      (opts.parse s).toOption.map Lean.Json.compress == (Lean.Json.parse s).toOption.map Lean.Json.compress)
  check ref "unique mode rejects malformed documents and trailing data"
    (["[1,]", "{\"a\":1,}", "{\"a\" 1}", "01", "[]0", "\"\\q\"", ""].all fun s =>
      match opts.parse s with | .error e => e.code == .jsonInvalid | .ok _ => false)
  check ref "paths distinguish literal dots, brackets, empty keys and root"
    (renderPath #[.key "a.b"] == "[\"a.b\"]" && renderPath #[.key "a", .key "b"] == "a.b" &&
     renderPath #[.key "a[0]"] == "[\"a[0]\"]" && renderPath #[.key ""] == "[\"\"]" &&
     renderPath #[.key "<root>"] == "[\"<root>\"]")
  check ref "paths escape quote, backslash, newline, and bidi controls"
    (renderPath #[.key "\"\\"] == "[\"\\\"\\\\\"]" &&
     renderPath #[.key "a\nb"] == "[\"a\\u000ab\"]" &&
     renderPath #[.key (String.singleton (Char.ofNat 0x202e))] == "[\"\\u202e\"]")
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

  let s ← ref.get
  IO.println s!"\n{s.passed} passed, {s.failed} failed"
  return if s.failed == 0 then 0 else 1

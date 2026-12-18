import Tests.Support

open Leandantic

namespace Tests.Models

def run (ref : IO.Ref Stats) : IO Unit := do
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

end Tests.Models

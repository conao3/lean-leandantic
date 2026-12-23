import Leandantic.Error

/-!
# Input limits for JSON text

`Lean.Json.parse` builds `10 ^ e` for a number with a positive exponent and recurses
on nesting, so hostile text such as `1e999999999` or 100 000 nested `[` costs time,
memory or stack before any validation runs. `JsonLimits.scan` is a single linear pass
over the raw text, run before parsing. It tracks string literals and backslash escapes,
so brackets and `e` inside strings (even after `\"`) are never counted.
-/

namespace Leandantic

/-- Limits applied to JSON text before it is parsed. -/
structure JsonLimits where
  /-- Maximum nesting depth of `[` / `{`. -/
  maxDepth : Nat := 128
  /-- Maximum magnitude of a number's decimal exponent (`1e400`, `1e-400` are allowed). -/
  maxExponent : Nat := 400
  /-- Maximum UTF-8 bytes, including quotes, escapes, and whitespace. -/
  maxBytes : Nat := 8 * 1024 * 1024
  /-- Maximum digits in total across the integer and fractional parts of one numeric token. -/
  maxMantissaDigits : Nat := 4096
  deriving Repr, Inhabited

namespace JsonLimits

/-- An error for an exceeded limit; it carries no input. -/
def limitError (code : ErrorCode) (msg : String) : Option ErrorDetail :=
  some { loc := #[], code, msg }

/-- Scan raw JSON text; `some e` describes the first limit exceeded. The error never
contains the input, only the character offset. -/
def scan (lim : JsonLimits) (s : String) : Option ErrorDetail := Id.run do
  if s.utf8ByteSize > lim.maxBytes then
    return limitError .jsonTooLarge s!"JSON text exceeds {lim.maxBytes} UTF-8 bytes"
  let mut inStr := false
  let mut esc := false
  let mut depth := 0
  let mut prevDigit := false
  let mut inExp := false
  let mut expStart := false
  let mut expVal := 0
  let mut mantissaDigits := 0
  let mut off := 0
  for c in s do
    off := off + 1
    if inStr then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inStr := false
      continue
    if inExp then
      if c.isDigit then
        expStart := false
        expVal := min (expVal * 10 + (c.toNat - '0'.toNat)) (lim.maxExponent + 1)
        if expVal > lim.maxExponent then
          return limitError .jsonExponentTooLarge
              s!"JSON number exponent exceeds the limit of {lim.maxExponent} (at offset {off - 1})"
        continue
      else if expStart && (c == '+' || c == '-') then
        expStart := false
        continue
      else
        inExp := false
    if c.isDigit then
      mantissaDigits := mantissaDigits + 1
      if mantissaDigits > lim.maxMantissaDigits then
        return limitError .jsonMantissaTooLarge
          s!"JSON number mantissa exceeds {lim.maxMantissaDigits} digits (at offset {off - 1})"
    else if c != '.' then
      mantissaDigits := 0
    if c == '"' then inStr := true
    else if c == '[' || c == '{' then
      depth := depth + 1
      if depth > lim.maxDepth then
        return limitError .jsonTooDeep
            s!"JSON nesting exceeds the maximum depth of {lim.maxDepth} (at offset {off - 1})"
    else if c == ']' || c == '}' then depth := depth - 1
    else if (c == 'e' || c == 'E') && prevDigit then
      inExp := true
      expStart := true
      expVal := 0
    prevDigit := c.isDigit
  return none

end JsonLimits

end Leandantic

import Leandantic

/-!
# Example: models declared with `leandantic_model`

Every field name and every constraint is written once; the structure, schema,
`Model` / `LawfulModel` instances, API and theorems are generated.
-/

open Leandantic

/-- A person: `age >= 18`, optional `email`, `admin` defaults to `false`. -/
leandantic_model Person where
  name  : Codec.string
  age   : Codec.nat.atLeast 18
  email : Codec.option Codec.string := none
  admin : Codec.bool := false

namespace Shop

/-- An order line: non-empty `sku`, `qty <= 100`, `tags` default to `[]`. -/
leandantic_model Item where
  sku  : Codec.string.minLength 1
  qty  : Codec.nat.atMost 100
  tags : Codec.list Codec.string := []

/-- An order: a nested `Person` and a list of nested `Item`s. -/
leandantic_model Order where
  id    : Codec.nat
  buyer : Codec.model Person
  items : Codec.list (Codec.model Item)
  note  : Codec.option Codec.string := none

end Shop

/-! ## Constraints are proofs you can take out of the value -/

theorem Person.adult (p : Person) : 18 ≤ p.age.val := p.age.property

theorem Person.validate_adult {j : Lean.Json} {p : Person} (_ : Person.validate j = .ok p) :
    18 ≤ p.age.val := p.age.property

theorem Shop.Item.sku_nonempty (i : Shop.Item) : 1 ≤ i.sku.val.length := i.sku.property

theorem Shop.Order.buyer_adult (o : Shop.Order) : 18 ≤ o.buyer.age.val := o.buyer.age.property

theorem Shop.Order.qty_le (o : Shop.Order) : ∀ i ∈ o.items, i.qty.val ≤ 100 :=
  fun i _ => i.qty.property

/-- Defaults are structure defaults too: `email` and `admin` may be omitted. -/
def Person.sample : Person := { name := "Ann", age := ⟨30, by decide⟩ }

example : Person.sample.admin = false := rfl
example : Person.sample.email = none := rfl

/-- The generated keys theorem, instantiated. -/
example (o : Shop.Order) :
    (Shop.Order.schema.encode o).map Prod.fst = ["id", "buyer", "items", "note"] :=
  Shop.Order.dump_keys o

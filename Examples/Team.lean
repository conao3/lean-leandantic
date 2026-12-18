import Examples.User

/-!
# Example: `Team` (nested models, lists, optional fields, string constraints)
-/

open Leandantic

structure Team where
  name : String
  name_ne : 1 ≤ name.length
  members : List User
  tags : List String
  description : Option String

namespace Team

def schema : ObjCodec Team Team :=
  (fun (name : {s : String // 1 ≤ s.length}) members tags description =>
      { name := name.val, name_ne := name.property, members, tags, description : Team })
    <$> field "name" (Codec.string.minLength 1) (fun t => ⟨t.name, t.name_ne⟩)
    <*> field "members" (Codec.list (Codec.model User)) (·.members)
    <*> fieldD "tags" (Codec.list Codec.string) [] (·.tags)
    <*> optField "description" Codec.string (·.description)

end Team

instance : Model Team := ⟨"Team", Team.schema⟩
instance : LawfulModel Team := by leandantic_lawful Team.schema

derive_leandantic Team

namespace Team

instance : BEq Team :=
  ⟨fun a b => a.name == b.name && a.members == b.members && a.tags == b.tags &&
    a.description == b.description⟩

/-- Round trip on `Lean.Json` values for nested models with lists and options. -/
theorem validate_dumpJsonValue (t : Team) : Team.validate t.dumpJsonValue = .ok t :=
  Model.validate_dumpJsonValue t

/-- Every member of every validated team is an adult. -/
theorem members_adult (t : Team) : ∀ u ∈ t.members, 18 ≤ u.age := fun u _ => u.adult

end Team

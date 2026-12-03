-- External types shared by the extracted crates, so that each type is declared only once.
-- Each crate's `TypesExternal.lean` imports this file.
--
-- These types are opaque: nothing is assumed about them except that they exist.
import Aeneas

/-- [blst::min_pk::PublicKey] -/
@[rust_type "blst::min_pk::PublicKey"]
axiom blst.min_pk.PublicKey : Type

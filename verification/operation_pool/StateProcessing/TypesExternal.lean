-- [state_processing]: external types.
--
-- Hand-written from `TypesExternal_Template.lean`. Every type here stays opaque: the public key
-- types and the payloads of error variants that the `verify_exit` cores never build or inspect.
import Aeneas

/-- [blst::min_pk::PublicKey] -/
@[rust_type "blst::min_pk::PublicKey"]
axiom blst.min_pk.PublicKey : Type

/-- [bls::generic_public_key_bytes::GenericPublicKeyBytes] -/
@[rust_type "bls::generic_public_key_bytes::GenericPublicKeyBytes"]
axiom bls.generic_public_key_bytes.GenericPublicKeyBytes (Pub : Type _) : Type

/-- [ssz_types::Error] -/
@[rust_type "ssz_types::Error"]
axiom ssz_types.Error : Type

/-- [types::state::beacon_state::BeaconStateError] -/
@[rust_type "types::state::beacon_state::BeaconStateError"]
axiom types.state.beacon_state.BeaconStateError : Type

/-- [state_processing::consensus_context::ContextError] -/
axiom consensus_context.ContextError : Type

/-- [state_processing::per_block_processing::signature_sets::Error] -/
axiom per_block_processing.signature_sets.Error : Type

-- [state_processing]: external types.
--
-- Hand-written from `TypesExternal_Template.lean`. Every type here stays opaque: the public key
-- bytes and the payloads of error variants that the `verify_exit` cores never build or inspect.
-- `blst::min_pk::PublicKey` is in `ExternalTypes.lean`, which holds the types that extracted crates
-- share.
import Aeneas

/-- [blst::min_pk::PublicKey] -/
--@[rust_type "blst::min_pk::PublicKey"]
--axiom blst.min_pk.PublicKey : Type

/-- [bls::generic_public_key_bytes::GenericPublicKeyBytes]
    Source: 'crypto/bls/src/generic_public_key_bytes.rs'
    Name pattern: [bls::generic_public_key_bytes::GenericPublicKeyBytes]
    Visibility: public -/
@[rust_type "bls::generic_public_key_bytes::GenericPublicKeyBytes"]
axiom bls.generic_public_key_bytes.GenericPublicKeyBytes (Pub : Type _) : Type

/-- [ssz_types::Error]
    Source: '/cargo/git/checkouts/ssz_types-19f835ca387d51e3/8955d22/src/lib.rs'
    Name pattern: [ssz_types::Error]
    Visibility: public -/
@[rust_type "ssz_types::Error"]
axiom ssz_types.Error : Type

/-- [types::state::beacon_state::BeaconStateError]
    Source: 'consensus/types/src/state/beacon_state.rs'
    Name pattern: [types::state::beacon_state::BeaconStateError]
    Visibility: public -/
@[rust_type "types::state::beacon_state::BeaconStateError"]
axiom types.state.beacon_state.BeaconStateError : Type

/-- [state_processing::consensus_context::ContextError]
    Source: 'consensus/state_processing/src/consensus_context.rs'
    Visibility: public -/
axiom consensus_context.ContextError : Type

/-- [state_processing::per_block_processing::signature_sets::Error]
    Source: 'consensus/state_processing/src/per_block_processing/signature_sets.rs'
    Visibility: public -/
axiom per_block_processing.signature_sets.Error : Type

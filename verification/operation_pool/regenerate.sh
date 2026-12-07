#!/usr/bin/env bash
#
# Regenerate the Generated.lean of each library, the Lean translation of the Rust. CI runs this
# script and fails if a result differs from the committed file.
set -euo pipefail

CHARON=${CHARON:-charon}
AENEAS=${AENEAS:-aeneas}

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO="$(cd "$HERE/../.." && pwd)"
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

# Translate the crate in directory $1 into $2/Generated.lean. The other arguments select what to
# translate. The rest of the crate stays opaque.
translate() {
    local crate_dir="$1" lib="$2"
    shift 2
    # Charon: Rust to LLBC. It compiles with its own nightly, so it gets its own target directory.
    # Feature unification: `operation_pool` does not compile alone, because one of its
    # dependencies needs a feature that only other workspace members turn on.
    # `-- --lib`: without it Charon translates the crate's binaries into opaque bodies.
    (
        cd "$REPO/$crate_dir"
        CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$REPO/target/charon}" \
        CARGO_RESOLVER_FEATURE_UNIFICATION=workspace \
            "$CHARON" cargo --preset=aeneas --opaque crate "$@" \
            --dest-file "$OUT/pure.llbc" -- --lib -Zfeature-unification
    )
    # Aeneas: LLBC to Lean. It names the output after the LLBC file.
    "$AENEAS" -backend lean "$OUT/pure.llbc" -dest "$OUT"
    mv "$OUT/Pure.lean" "$HERE/$lib/Generated.lean"
    echo "wrote $HERE/$lib/Generated.lean"
}

# `--start-from`: the functions to translate. `--include`: what they use that is translated too.
# Nothing generic over `EthSpec` is reachable from these functions. `--opaque`: types that the
# included code names and that stay opaque.
VERIFY_EXIT='crate::per_block_processing::verify_exit'
VERIFY_PROPOSER_SLASHING='crate::per_block_processing::verify_proposer_slashing'
translate consensus/state_processing StateProcessing \
    --start-from "$VERIFY_EXIT::verify_exit_validator_checks" \
    --start-from "$VERIFY_EXIT::verify_exit_pending_balance" \
    --start-from "$VERIFY_PROPOSER_SLASHING::verify_proposer_is_slashable" \
    --include "$VERIFY_EXIT" \
    --include "$VERIFY_PROPOSER_SLASHING" \
    --include 'crate::per_block_processing::errors' \
    --include 'types::validator::validator' \
    --include 'types::core::slot_epoch' \
    --opaque 'types::state::beacon_state::BeaconStateError' \
    --opaque 'crate::per_block_processing::signature_sets::Error' \
    --opaque 'crate::consensus_context::ContextError' \
    --opaque 'ssz_types::Error' \
    --opaque 'ssz::BitfieldError'

translate beacon_node/operation_pool OperationPool \
    --start-from 'crate::filter_limit_operations' \
    --include 'crate::filter_limit_operations'

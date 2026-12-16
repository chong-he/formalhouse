import StateProcessing.VerifyExit
import StateProcessing.VerifyProposerSlashing
import OperationPool.Bridge.Scalars
import EthLibOps

/-!
# From Lighthouse's checks to the spec's gates

Lighthouse's `verify_exit` reads four things from its `BeaconState`: the exiting validator's
record, the current epoch, the validator's pending balance to withdraw, and two constants of the
chain spec. `verify_proposer_slashing` reads the proposer's record and the current epoch.
`StateView` names those reads. `StateCorr view s` says that they agree with the spec state `s`.
That agreement is TRUSTED: `BeaconState<E>` and its accessors are not extracted.

Three theorems are the bridge. `exitGates_of_coresOk`: when both extracted cores of
`verify_exit` accept an exit on a view that corresponds to `s`, the spec's `ExitGates` hold for
that exit on `s`. `proposerSlashingGates_of_coreOk`: when the extracted core of
`verify_proposer_slashing` accepts a proposer, the spec's `ProposerSlashingGates` hold for a
slashing of that proposer. `isSlashableValidator_of_slashableOn`: a validator that the extracted
`Validator::is_slashable_at` accepts is slashable by the spec's `is_slashable_validator`.

`exitChecks_of_ok`, `pendingZero_of_ok` and `proposerChecks_of_ok` read what a core that returns
`Ok` has checked, from the theorems of `StateProcessing`.

The spec is EthLib's. `ExitGates` and `ProposerSlashingGates` are in `EthLibOps`, which names the
checks of EthLib's `processVoluntaryExit` and `processProposerSlashing`.

Names: this file opens the spec's namespace. Extracted Rust items are written with their full
names, because both sides define `Validator`, `Epoch` and `VoluntaryExit`.
-/

namespace OperationPool.Bridge

open EthLib EthLib.Consensus
open EthLibOps

/-- The Rust `Validator`. -/
abbrev RValidator : Type := state_processing.types.validator.validator.Validator

/-- The Rust `VoluntaryExit`. -/
abbrev RVoluntaryExit : Type := state_processing.types.exit.voluntary_exit.VoluntaryExit

/-- What `verify_exit` reads from Lighthouse's `BeaconState` and `ChainSpec`.
Refer to the function `verify_exit` in Lighthouse -/
structure StateView where
  /-- `state.validators().get(index as usize)`. -/
  validatorAt : Aeneas.Std.U64 → Option RValidator
  /-- `state.current_epoch()`. -/
  currentEpoch : Aeneas.Std.U64
  /-- `state.get_pending_balance_to_withdraw(index as usize).ok()`. -/
  pendingAt : Aeneas.Std.U64 → Option Aeneas.Std.U64
  /-- `spec.far_future_epoch`. -/
  farFutureEpoch : Aeneas.Std.U64
  /-- `spec.shard_committee_period`. -/
  shardCommitteePeriod : Aeneas.Std.U64

/-- The core of `verify_proposer_slashing` accepts the proposer on the view. -/
def ProposerCoreOk (view : StateView) (proposerIndex : Aeneas.Std.U64) : Prop :=
  state_processing.per_block_processing.verify_proposer_slashing.verify_proposer_is_slashable
      (view.validatorAt proposerIndex) proposerIndex view.currentEpoch =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())

/-- The view has a validator at `index`, and `Validator::is_slashable_at` accepts it at the
current epoch. This is the check that `AttesterSlashingMaxCover::new` makes on each validator
that both attestations of a slashing name. -/
def SlashableOn (view : StateView) (index : Aeneas.Std.U64) : Prop :=
  ∃ v, view.validatorAt index = some v ∧
    state_processing.types.validator.validator.Validator.is_slashable_at v view.currentEpoch =
      Aeneas.Std.Result.ok true

/-- Both cores of `verify_exit` accept the exit on the view. -/
def CoresOk (view : StateView) (exit : RVoluntaryExit) : Prop :=
  state_processing.per_block_processing.verify_exit.verify_exit_validator_checks
      (view.validatorAt exit.validator_index) exit view.currentEpoch view.farFutureEpoch
      view.shardCommitteePeriod =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ()) ∧
  state_processing.per_block_processing.verify_exit.verify_exit_pending_balance
      exit.validator_index (view.pendingAt exit.validator_index) =
    Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())

/-- When the record checks of `verify_exit` return `Ok`, there is a validator, and its record
passes each check. The comparisons are on natural numbers: the sum in the last one does not
wrap. -/
theorem exitChecks_of_ok {validator : Option RValidator} {exit : RVoluntaryExit}
    {currentEpoch farFutureEpoch shardCommitteePeriod : Aeneas.Std.U64}
    (h : state_processing.per_block_processing.verify_exit.verify_exit_validator_checks
        validator exit currentEpoch farFutureEpoch shardCommitteePeriod =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())) :
    ∃ v, validator = some v ∧
      -- the validator is active
      v.activation_epoch.val ≤ currentEpoch.val ∧ currentEpoch.val < v.exit_epoch.val ∧
      -- it has not initiated an exit
      v.exit_epoch = farFutureEpoch ∧
      -- the epoch of the exit has been reached
      exit.epoch.val ≤ currentEpoch.val ∧
      -- it has been active for the shard committee period
      v.activation_epoch.val + shardCommitteePeriod.val ≤ currentEpoch.val := by
  rw [state_processing.verify_exit_validator_checks_eq] at h
  cases validator with
  | none => simp at h
  | some v =>
    have hadd := Aeneas.Std.U64.checked_add_bv_spec v.activation_epoch shardCommitteePeriod
    refine ⟨v, rfl, ?_⟩
    simp only [Aeneas.Std.Result.ok.injEq] at h
    -- A check that fails returns an error, so each one passed.
    by_cases hactive : v.activation_epoch.val ≤ currentEpoch.val ∧
        currentEpoch.val < v.exit_epoch.val
    swap
    · simp [hactive] at h
    by_cases hnotExited : v.exit_epoch = farFutureEpoch
    swap
    · simp [hactive, hnotExited] at h
    subst hnotExited
    by_cases hfuture : currentEpoch.val < exit.epoch.val
    · simp [hactive, hfuture] at h
    cases hsum : Aeneas.Std.U64.checked_add v.activation_epoch shardCommitteePeriod with
    | none => simp [hactive, hfuture, hsum] at h
    | some earliest =>
      rw [hsum] at hadd
      dsimp only at hadd
      by_cases hold : earliest.val ≤ currentEpoch.val
      · exact ⟨hactive.1, hactive.2, rfl, by omega, by omega⟩
      · simp [hactive, hfuture, hsum, hold] at h

/-- When the pending-balance check of `verify_exit` returns `Ok`, a pending balance that was
computed is zero. -/
theorem pendingZero_of_ok {validatorIndex : Aeneas.Std.U64} {pending : Option Aeneas.Std.U64}
    (h : state_processing.per_block_processing.verify_exit.verify_exit_pending_balance
        validatorIndex pending =
      Aeneas.Std.Result.ok (Aeneas.Std.core.result.Result.Ok ())) :
    ∀ p, pending = some p → p.val = 0 := by
  rw [state_processing.verify_exit_pending_balance_eq] at h
  rintro p rfl
  by_cases hp : p = 0#u64
  · simp [hp]
  · simp [hp] at h

/-- When the core of `verify_proposer_slashing` returns `Ok`, there is a proposer, and
`Validator::is_slashable_at` accepts it. -/
theorem proposerChecks_of_ok {view : StateView} {proposerIndex : Aeneas.Std.U64}
    (h : ProposerCoreOk view proposerIndex) : SlashableOn view proposerIndex := by
  unfold ProposerCoreOk at h
  rw [state_processing.verify_proposer_is_slashable_eq] at h
  cases hv : view.validatorAt proposerIndex with
  | none => simp [hv] at h
  | some v =>
    refine ⟨v, hv, ?_⟩
    rw [hv] at h
    rw [state_processing.is_slashable_at_eq]
    by_cases hc : v.slashed = false ∧ v.activation_epoch.val ≤ view.currentEpoch.val ∧
        view.currentEpoch.val < v.withdrawable_epoch.val
    · simp [hc]
    · simp [hc] at h

section

variable {preset : Preset} {fork : Base.Fork} {config : Config}

/-- The reads of `view` agree with the spec state `s`. -/
structure StateCorr (config : Config) (electra : .pectra ≤ fork) (view : StateView)
    (s : BeaconState preset fork) : Prop where
  /-- The current epoch is the epoch of the state's slot. -/
  epoch : u64ToSpec view.currentEpoch = getCurrentEpoch s
  /-- `far_future_epoch` is the spec's `FAR_FUTURE_EPOCH`. -/
  farFuture : u64ToSpec view.farFutureEpoch = FAR_FUTURE_EPOCH
  /-- `shard_committee_period` is the spec's `SHARD_COMMITTEE_PERIOD`. -/
  period : u64ToSpec view.shardCommitteePeriod = config.SHARD_COMMITTEE_PERIOD
  /-- If Lighthouse has a validator v at index i, the EthLib spec has a validator x at index i-/
  validator : ∀ (i : Aeneas.Std.U64) (v : RValidator), view.validatorAt i = some v →
    -- the activation epochs etc the same in EthLib and Lighthouse
    ∃ x, getValidator s (u64ToSpec i) = .ok x ∧
      x.activationEpoch = u64ToSpec v.activation_epoch ∧
      x.exitEpoch = u64ToSpec v.exit_epoch ∧
      x.withdrawableEpoch = u64ToSpec v.withdrawable_epoch ∧
      x.slashed = v.slashed
  /-- The pending balance was computed: the state has a pending partial withdrawals queue, and
  the sum over it did not overflow. -/
  pendingSome : ∀ i : Aeneas.Std.U64, ∃ p, view.pendingAt i = some p
  /-- The pending balance is at least each pending amount of the validator, as a sum that did
  not overflow is. -/
  pendingBound : ∀ (i p : Aeneas.Std.U64), view.pendingAt i = some p →
    ∀ q ∈ (s.pendingPartialWithdrawals electra).data, q.validatorIndex = u64ToSpec i →
      q.amount.toNat ≤ p.val

variable {electra : .pectra ≤ fork}

/-- An exit that both cores of `verify_exit` accept passes the spec's gates on the corresponding
state. `sve` is the spec's form of the exit: same validator index and same epoch. -/
theorem exitGates_of_coresOk {view : StateView} {s : BeaconState preset fork}
    --  Lighthouse's state (view) and the EthLib spec state s agree
    (hcorr : StateCorr config electra view s)
    -- `exit` is the Lighthouse exit, `sve` is the EthLib one
    {exit : RVoluntaryExit} {sve : SignedVoluntaryExit}
    -- both Lighthouse and EthLib have the same validator index and exit epoch
    (hidx : sve.message.validatorIndex = u64ToSpec exit.validator_index)
    (hepoch : sve.message.epoch = u64ToSpec exit.epoch)
    -- Lighthouse's verify_exit returns Ok(())
    -- there is a spec (EthLib) validator x where ExitGates is true
    (hok : CoresOk view exit) : ∃ x, ExitGates config electra s sve x := by
  obtain ⟨hchecks, hpending⟩ := hok
  obtain ⟨v, hv, hfrom, huntil, hnotExited, hnotFuture, holdEnough⟩ := exitChecks_of_ok hchecks
  obtain ⟨x, hx, hact, hexit, _⟩ := hcorr.validator _ v hv
  refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hidx]
    exact hx
  · unfold isActiveValidator
    rw [hact, hexit, ← hcorr.epoch]
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, u64ToSpec_toNat]
    exact ⟨hfrom, huntil⟩
  · rw [hexit, hnotExited]
    exact hcorr.farFuture
  · rw [hepoch, ← hcorr.epoch, UInt64.le_iff_toNat_le, u64ToSpec_toNat, u64ToSpec_toNat]
    exact hnotFuture
  · rw [hact, ← hcorr.epoch, ← hcorr.period, u64ToSpec_toNat, u64ToSpec_toNat,
      u64ToSpec_toNat]
    exact holdEnough
  · intro q hq hqidx
    obtain ⟨p, hp⟩ := hcorr.pendingSome exit.validator_index
    have hp0 : p.val = 0 := pendingZero_of_ok hpending p hp
    have hle := hcorr.pendingBound _ p hp q hq (hqidx.trans hidx)
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_zero]
    omega

/-- A validator that `Validator::is_slashable_at` accepts on the view is in the registry of the
corresponding state and slashable there, by the spec's `is_slashable_validator`. -/
theorem isSlashableValidator_of_slashableOn {view : StateView} {s : BeaconState preset fork}
    (hcorr : StateCorr config electra view s) {index : Aeneas.Std.U64}
    (h : SlashableOn view index) :
    ∃ x, getValidator s (u64ToSpec index) = .ok x ∧
      isSlashableValidator x (getCurrentEpoch s) = true := by
  obtain ⟨v, hv, hslash⟩ := h
  rw [state_processing.is_slashable_at_eq] at hslash
  have hc : v.slashed = false ∧ v.activation_epoch.val ≤ view.currentEpoch.val ∧
      view.currentEpoch.val < v.withdrawable_epoch.val := by
    simpa using hslash
  obtain ⟨x, hx, hact, _, hwd, hsl⟩ := hcorr.validator _ v hv
  refine ⟨x, hx, ?_⟩
  unfold isSlashableValidator
  rw [hsl, hact, hwd, ← hcorr.epoch, hc.1]
  simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64ToSpec_toNat]
  exact ⟨hc.2.1, hc.2.2⟩

/-- A proposer that the core of `verify_proposer_slashing` accepts passes the spec's gates on
the corresponding state. `ps` is the spec's form of a slashing of that proposer. -/
theorem proposerSlashingGates_of_coreOk {view : StateView} {s : BeaconState preset fork}
    (hcorr : StateCorr config electra view s) {proposerIndex : Aeneas.Std.U64}
    {ps : ProposerSlashing} (hidx : slashedIndex ps = u64ToSpec proposerIndex)
    (hok : ProposerCoreOk view proposerIndex) : ProposerSlashingGates s ps := by
  obtain ⟨x, hx, hslashable⟩ :=
    isSlashableValidator_of_slashableOn hcorr (proposerChecks_of_ok hok)
  exact ⟨x, by rw [hidx]; exact hx, hslashable⟩

end

end OperationPool.Bridge

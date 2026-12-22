# S54 · Kit revision for #788 (M329)

A maintainer accepted [#788](https://github.com/WolframInstitute/Rule30PrizeKit/pull/788) with changes before the merge:
state the window argument for any family of periodic templates, state `finite_off` and `finite_alternative` for
such a family, and leave the 28-sample instance in the essay. Record: [README §8](../README.md#8-maintainers-changes-on-788-m329).

* [Rule30Quiet.lean](Rule30Quiet.lean): the revised kit module. `Templates F P n`, `Follows`, `Matches`,
  `bridge`, `failed_starts`, `failed_starts_or_pair`; `front` and `finite_lag` unchanged; `sampled_lag` for white
  dates T+q·k, q ≥ 1; `finite_off` (n < P) and `finite_alternative` (n ≥ 1) for every family.
* [QuietCheck.lean](QuietCheck.lean): outside the kit. The 29 calendars form `Templates _ 28 14`, and the posted
  `off14`, `off15_or_splice`, `finite_off` and `finite_alternative` follow from the general statements. Run it
  from a kit checkout with the module: `lake env lean QuietCheck.lean`.
* [kit/](kit/): `revise.py` applies the module and row to the branch that adds the module; `kit_check.sh` runs the
  partial check on [headlines.txt](kit/headlines.txt), a control, `leanchecker`, a timed compile and the dependency
  check; [row.md](kit/row.md), [pr-body.md](kit/pr-body.md) (the PR text as pushed), [reply.md](kit/reply.md)
  (drafted, not posted). Outputs in [kit/check/](kit/check/).

Digests in [SHA256SUMS](SHA256SUMS).

# S50 revision for claudeM5

R336 · 21 December 2026 · [Release review](../README.md)

These are proposed assembly inputs. The sealed packet and the original assembly directory are unchanged. [Checked copies](../S50-review-files.zip) include a notebook and a four-file kit patch for `5193a04`. The archive omits posting tools and seals.

1. Apply the six files here over the matching paths in [assembly](../../assembly/) in the working copy for the next packet. Keep the title, authors, agent, portal headlines and source. In particular the portal still needs `moving` and the eight-tick shield.
2. Run the revised [kit_form.py](kit/kit_form.py) in its usual assembly location on clean kit main. It replaces the two inductions leading to the boundary with a call to `Rule30WesternReferences.Stripe.diagonal` after `Rule30CenterRuns.black_triangle_evol`. The ten remaining signatures are unchanged. The revised [kit_check.sh](kit/kit_check.sh) omits only `moving` when translating the eleven portal headlines. Review the bridge and check the kit receipt. In the [PR draft](kit/pr-body.md), update the base, counts and timing if the kit has moved. Fill both portal links in the [row](kit/row.md) and the one in the PR once the ID exists.
3. Build the kit catalogue and use the existing packet assembly, notebook and seal steps with a fresh output name. The older verifier needs no change. The [essay](essay-draft.md) and [206-word abstract](abstract.txt) are the inputs to the checked notebook. A new kernel can change the notebook digest.
4. Return the sealed files for the final comparison. The mathematical change is confined to the kit boundary proof. All portal checker inputs stay fixed at the current verifier pin.

The checked kit tree before inserting a portal ID is `c9a696631a1190471506a7f4ca6a501e86d91aba`. The module and patch digests are in [review-files.sha256](../review-files.sha256).

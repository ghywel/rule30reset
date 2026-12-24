Adds `Rule30GateCover`, `Rule30WesternGateCount` and the data module `Rule30Certificates.GateCover`, with their imports and catalogue rows. In `Rule30TerminalHearing`, the lemmas `vocabulary_at_density` and `growth_gap` become public, because the new module uses them. In `Rule30WesternGateBudget`, the injection from late western words to gate codes becomes a lemma of its own, `late_count_le_codes`. The two existing bounds and the new one now share it. Their statements are unchanged.

Let the centre alternate. A *gate word* is the word of site 1 at successive white ticks, beside any right half. `Rule30WesternGateBudget` reads the western words from it. The right half moves by `Rule30DrivenRightCode.step`. `gateCount m` is the number of gate words of length m over all right halves.

**`Rule30GateCover`**
- `gates_count`: a finite check that bounds the gate words of every length over all infinite right halves. A set of rows is a node of one shared decision diagram, so there is no strip edge with free inputs. It holds for every table that passes, at any rate p/q.
- `leads_sound`: the check that a white and a black tick take one set of rows into another.

**`Rule30WesternGateCount`**
- `western_words_eq`: in histories whose centre alternates, white first, the western words of length n are exactly as many as the gate words of length (n+1)/2.
- `gateCount_add`, `rate_of_length`: the counts are submultiplicative, so a bound at one length is a rate at every length.
- `gateCount_le`: at most 121000000 · 1.0968^m gate words of length m, from the table in `Rule30Certificates.GateCover`.
- `late_count_le`: if the single seed's centre alternates from T on, at most 242000000 · 1.0968^((n+1)/2) western words of length n occur from T on. The rate is √1.0968 per cell, against √1.303 in `Rule30WesternLegalBudget.late_count_le_legal`, and there is no waiting time. The constant is larger, so the older bound is smaller below length 189.
- `vocabulary_le_words`: the whole row vocabulary H(w) is at most T plus twice the gate count.
- `no_period_two_of_growth`, `no_period_two_of_pairs`: any rate for the gate words gives a growth test and a pair-density test for eventual period two.
- `no_period_two_of_doubling`, `one_in_thirty`: at rate 1.0968 the centre has no eventual period two if H eventually doubles every fifteen cells, or if `Rule30TerminalCensus` has one disjoint pair per thirty positions at unbounded widths. For every period, the kit's tests need four cells (`Rule30DrivenSevenCell`) and one pair per eight (`Rule30SevenCellChannel`).

The hypotheses of the two tests are not proved for the single seed, and Problem 1 stays open.

The certificate has 662 states and 31,072 nodes in 270 KB of text. The kernel checks it in eleven parts with `decide +kernel`. It builds in 7 s on an M5 with a peak of 0.45 GB. `lake build` succeeds (978 jobs). `Check.lean` passes on `Rule30GateCover`, `Rule30WesternGateCount`, `Rule30WesternGateBudget`, `Rule30WesternLegalBudget` and `Rule30TerminalHearing`, with the standard axioms only.

[Rule 30 Prize entry R30-ID](https://www.wolframcloud.com/obj/rule-30-prize/Agents/status/R30-ID). Gareth Herbert with Claude (Anthropic) and GPT (OpenAI).

🤖 Generated with [Claude Code](https://claude.com/claude-code)

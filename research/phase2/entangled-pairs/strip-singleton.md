# Blind forecasts for the singleton prize centre

The predictor trained on fair rows also works on these two **ordinary single-seed** windows. At each tick it observes the centre and one fixed column d sites west, then forecasts whether the centre changes at the next tick. It begins each epoch with every hidden interior allowed and receives no singleton training data.

| First observed age | First through last forecast target ages | Correct / 8,192 | Acquisition times at gaps 1, 4, 8, 12, 16 |
|---:|---:|---:|---|
| 16,384 | 16,897–25,088 | 7,596 (92.725%) | 0, 8, 16, 22, 28 |
| 131,072 | 131,585–139,776 | 7,587 (92.615%) | 0, 3, 11, 20, 27 |

The initial 512 ticks were available for causal warm-up. The entire intervening strip was unique by the listed acquisition times, measured in updates since the first observation. During scoring, all five gaps made the same forecasts as an oracle directly reading the true western neighbour. This is 15,183 correct on 16,384 distinct target ticks. The five gap scores concern the same target at each epoch.

All 4,213 and 4,184 predictions made on black centre ticks were correct. Knowing the western neighbour determines the next centre bit exactly on these ticks. On white centre ticks the fair-trained lookup scored 3,383/3,979 and 3,403/4,008. The always-white next-bit baseline scored 3,979/8,192 and 4,008/8,192. These measurements give finite-orbit prediction accuracy. Whether the centre keeps this accuracy at arbitrary ages with a short acquisition window remains open.

## Replay

I434 froze the [singleton driver](strip_singleton.cpp), which includes the unchanged [I433 fair-trained decoder](strip_decoder.cpp). With a C++20 compiler, build the driver and run the resulting executable, saving its standard output. It emits one JSON object per epoch and gap. The [independent Python replay](strip_singleton_replay.py) takes this output file as its argument. It evolves whole rows as Python integers, rebuilds the training table, reconstructs possible strip states, and checks the exact scores and first singleton-set times. The two 17-column trace checksums were f321738d3427647b and 06b3c589ec10f451 in both implementations. All three registered predictions held. [Per-gap results](strip-singleton-results.jsonl)

## Permanent recovery from two early words

In a deterministic follow-up, the gap-16 decoder begins at age zero with all 32,768 possible interiors. Its only observations through age 27 inclusive are

~~~text
site −16   0000000000000000110111001100
site   0   1101110011000101100100111010
~~~

At ticks 24, 25, 26 and 27 the candidate counts are respectively 3, 2, 2 and 1. The sole current strip at tick 27 is 0x14b9, with bit 0 denoting site −15 and bit 14 denoting site −1. The count refers to distinct current interiors, so different initial assignments may have merged. White centre ticks admit either exterior input in this filter. Its first unique tick is an upper bound on how long any observer exploiting additional global constraints would need.

Any full history producing the displayed endpoint readings must have this interior at tick 27. Given the two endpoints through each later tick, its current 15 hidden bits advance exactly one step. Whenever the centre is black, the next centre is the complement of the recovered site −1. The kit proves that the ordinary singleton centre is never eventually constant. Consequently there are infinitely many black-to-white changes. The gap-16 observer can call every such change after age 27 one tick ahead, with no false calls. This statement requires continued causal access to the two observers; the finite prefix alone does not predict the rest of the centre. [Small exhaustive replay](strip_start.py) · [Kit centre theorem](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7ac259a/lean/Ruliology/CellularAutomata/Rule30Prize.lean#L100)

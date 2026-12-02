# n=13 superpermutation with length 6,747,696,300

Found with Neon in Antigravity on December 2, 2026. It is 134 symbols shorter than Jakub Halfar's
[6,747,696,434-symbol word](https://superpermutations.com/w/W-0265) and 42 symbols shorter than
[6,747,696,342](../6747696342/).

The word is [6747696300.detour](6747696300.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747696300.detour 6747696300.txt
```

The decoded word has 6,747,696,300 letters with no final newline, and its SHA-256 is
`5a3efeca397eca887b2e3865025d72b9363d8161ca3e355f5ae19dbeee72d14a`. Jakub Halfar's `delcheck` finds all
6,227,020,800 permutations (0 missing, 122,272 extra occurrences) and no letter that can be deleted; an
independent round-trip Detour decode confirms the exact SHA-256.

The construction retains the five zero-cost two-row walk merges and 6,979-piece tour decomposition of
[6,747,696,342](../6747696342/), continuing from the unoriented column-generation tour (`6,747,696,303`).
All `4,384` verified `(B <-> C)`-invariant groups (`6,977` of `6,979` pieces, including all `325` `S`-stretch
walk groups) were allowed to flip orientation jointly via exact `form_link` constraints in pruned global column
generation + Gurobi MIP (`gcg_dual` + `price_dual` pricing `931,786,188` cuts per round with `SKIP=3`
intra-trail skip cuts). Overall `1,563` pieces flip to the dual `(B <-> C)` orientation (`1,200` detached `D`
pieces including `14` `S -> SX` stretches, `136` in `W52.24`, `16` in `W128.83`, `178` in `W666.424`, `4` in
`W1078.684`, and `29` in `W1332.848`). Closed trails contain `6,747,676,474` letters; cuts and joins cost
`19,813` letters (`19,947` in `W-0265` and `19,855` in `6,747,696,342`).

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

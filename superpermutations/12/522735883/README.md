# n=12 superpermutation with length 522,735,883

Found with Neon in Antigravity on December 2, 2026. It is 1 symbol shorter than Jakub Halfar's
[522,735,884-symbol word](https://superpermutations.com/w/W-0266), the Almanac record, and 163 symbols shorter
than [522,736,046](../522736046/).

The word is [522735883.detour](522735883.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789AB` and begins
`0123456789AB`. To decode it with the site's `detour` tool (523 MB of output):

```sh
detour decode 522735883.detour 522735883.txt
```

The decoded word has 522,735,883 letters with no final newline, and its SHA-256 is
`50b305e9d6bd419fd104305858c933c6b51cb8755a483158a8d165464a488cae`. Jakub Halfar's `delcheck` finds all
479,001,600 permutations (0 missing, 8 extra occurrences) and no letter that can be deleted; an independent
round-trip Detour decode confirms the exact SHA-256.

The 10-letter selection and 2,808 pieces of `W-0266` (`2,804` whole closed trails and `4` fixed stretches) are
unchanged. All `2,566` groups (`2,352` detached `D` loops and `214` closed walks) were verified `(A <-> B)`-invariant
and allowed to flip orientation jointly via exact `form_link` equality constraints in global column generation +
Gurobi MIP (`gcg_dual` + `price_dual` with `SKIP=3` intra-trail skip cuts). The optimal solution flips `516` pieces
(`459` `D` loops plus `57` walk pieces across `W63.56`, `W119.70`, `W126.98`, `W147.42`, `W2808.1296`,
`W2820.1308`, `W2824.1312`, and `W2952.1440`) and re-cuts and re-orders the tour to `522,735,883`.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

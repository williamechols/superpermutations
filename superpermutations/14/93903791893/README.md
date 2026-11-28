# n=14 superpermutation with length 93,903,791,893

Found with Claude Opus 5.5 in Claude Code on November 27, 2026. It is 31,407 symbols shorter
than William Echols's [93,903,823,300-symbol word](https://superpermutations.com/w/W-0220)
([superpermutations/14/93903823300](../93903823300/)), the record on the Superpermutation Almanac when this word was
finished, which is built in the same way with earlier blocks. It is 34,668 shorter than Stefan
Djokovic's [93,903,826,561-symbol word](https://superpermutations.com/w/W-0218) and 43,887
shorter than Jay Pantone's [93,903,835,780-symbol word](https://superpermutations.com/w/W-0213).

The word is [93903791893.detour](93903791893.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABCD` and begins
`0123456789ABCD`. To decode it with the site's `detour` tool (94 GB of output):

```sh
detour decode 93903791893.detour 93903791893.txt
```

The decoded word has 93,903,791,893 letters with no final newline, and its SHA-256 is
`e909f02cf42958bedc0b4d196da01b8acb600bb9d4bccb4857bb6fa935bb5f5d`. Jakub Halfar's `delcheck` (with its limit of 13 symbols raised to 14)
finds all 87,178,291,200 permutations and no letter that can be deleted.

The selection on 12 letters is Stefan Djokovic's 8-letter carrier ([carrier-8.txt](carrier-8.txt), Q = 2,016, read
back from his [W-0203](https://superpermutations.com/w/W-0203)) transported four times, with two kinds of block
above its loops without a row, both solved directly on 12 letters with rows of any visible length (Jakub Halfar's
`gsegip.py` neighbourhood search). The 48 groups of seven get a (7,5) block ([block-7-5.txt.xz](block-7-5.txt.xz),
Q = 26,712, 4,641 loops without a row, 237 closed trails in 25 walks), started from the transport of a full and
short (7,4) block with the numbers of the one in Jay Pantone's [W-0190](https://superpermutations.com/w/W-0190)
([block-7-4.txt](block-7-4.txt)). The 336 single loops get an (8,4) block ([block-8-4.txt](block-8-4.txt),
Q = 3,414, 1,377 loops without a row, one walk with 3 closed trails). At n = 14 the blocks cost about 33,132 and
5,254 letters, against about 33,582 and 5,400 for the transported fillings used before.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

# n=14 superpermutation with length 93,903,823,300

Found with Claude Opus 5.5 in Claude Code on November 27, 2026. It is 3,261 symbols shorter
than Stefan Djokovic's [93,903,826,561-symbol word](https://superpermutations.com/w/W-0218), the record on the
Superpermutation Almanac when this word was finished, and 12,480 shorter than Jay Pantone's
[93,903,835,780-symbol word](https://superpermutations.com/w/W-0213).

The word is [93903823300.detour](93903823300.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABCD` and begins
`0123456789ABCD`. To decode it with the site's `detour` tool (94 GB of output):

```sh
detour decode 93903823300.detour 93903823300.txt
```

The decoded word has 93,903,823,300 letters with no final newline, and its SHA-256 is
`5e67fe91c77906bd958b2a90507ad7ddc3256e263b704459d1f76cb63f388a39`. Jakub Halfar's `delcheck` (with its limit of 13 symbols raised to 14)
finds all 87,178,291,200 permutations and no letter that can be deleted.

The selection on 12 letters is Stefan Djokovic's 8-letter carrier ([carrier-8.txt](carrier-8.txt), Q = 2,016, read
back from his [W-0203](https://superpermutations.com/w/W-0203)) transported four times, with two kinds of block
above its loops without a row. The 48 groups of seven get the transport of a full and short (7,4) block with the
numbers of the one in Jay Pantone's [W-0190](https://superpermutations.com/w/W-0190) ([block-7-4.txt](block-7-4.txt)). The 336 single
loops get a new (8,4) block ([block-8-4.txt](block-8-4.txt)), solved directly on 12 letters with rows of any visible
length (Q = 3,498, 1,299 loops without a row, one walk with one closed trail), with Jakub Halfar's `gsegip.py`. At
n = 14 it costs about 5,283 letters per block, against about 5,400 for the transported fillings used before.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

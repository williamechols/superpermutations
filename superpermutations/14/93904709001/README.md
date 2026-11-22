# n=14 superpermutation with length 93,904,709,001

Found with Claude Fable 5.2 in Claude Code on November 22, 2026. It is 30,746 symbols shorter than Jay Pantone's
[93,904,739,747-symbol word](https://superpermutations.com/w/W-0143), the record on the Superpermutation Almanac when
this word was finished, and 30,771 shorter than Jakub Halfar's
[93,904,739,772-symbol word](https://superpermutations.com/w/W-0135), on which it is built.

The word is [93904709001.detour](93904709001.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABCD` and begins
`0123456789ABCD`. To decode it with the site's `detour` tool (94 GB of output):

```sh
detour decode 93904709001.detour 93904709001.txt
```

The decoded word has 93,904,709,001 letters with no final newline, and its SHA-256 is
`12daa70aa920ca1930f7d87b118a91e905856409b56c4848e6a17a71c3fb830f`. Jakub Halfar's `delcheck` (with its limit of 13 symbols raised to 14)
finds all 87,178,291,200 permutations and no letter that can be deleted. A separate streaming bitmap check of the
decoded file also finds all of them.

The word keeps the 48 blocks of Halfar's word as they are: the 590 runs in which the block material stands in his
word (6.26 of the 93.9 billion letters) are copied letter for letter. Outside the blocks the closed walks of the
selection (read back from Halfar's word; it is the selection of his W-0085 with Jay Pantone's (7,5) block) are
joined: a small patch of loops through which several different walks pass gets new rows, of any length, so that those
walks become one. This is the move of Theo H.'s n = 12 word [W-0136](https://superpermutations.com/w/W-0136), read
off his selection; the patches are cycles of crossover options between walks, solved by an integer programme and
priced with Halfar's port rule. The rows of 22,671 of the 37 million loops outside the blocks changed, Q rose by
94,498, and the 10,752 walks became 1,680, which give 16,434 closed trails instead of 116,352. Each walk is written
as one chain of its closed trails, and the walks and the runs follow each other in a greedy order by overlap
(93,904,709,015 letters); `delcheck` then found 14 letters that could be deleted.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

# n=13 superpermutation with length 6,747,787,515

Found with Claude Fable 5.2 in Claude Code on November 22, 2026. It is 1,116 symbols shorter than the
[6,747,788,631-symbol word](../6747788631/) of this repository
([W-0141](https://superpermutations.com/w/W-0141)), the record on the Superpermutation Almanac when this word was
made, and 3,979 shorter than Jay Pantone's
[6,747,791,494-symbol word](https://superpermutations.com/w/W-0129), on which both are built.

The word is [6747787515.detour](6747787515.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747787515.detour 6747787515.txt
```

The decoded word has 6,747,787,515 letters with no final newline, and its SHA-256 is
`9b82f0e1190212bcaf1437c0abd3bd705dc2913f96008f893a539f3d0882cbbe`. Jakub Halfar's `delcheck` (on the word before relabelling) finds all
6,227,020,800 permutations and no letter that can be deleted. A separate streaming bitmap check of the decoded file
also finds all of them.

The word keeps the 48 blocks of Pantone's word as they are: the 54 runs in which the block material stands in his word
are copied letter for letter. Outside the blocks the closed walks of the selection (Jakub Halfar's selection N,
read back from Pantone's word) are joined: a small patch of loops through which several different walks pass gets
new rows, of any length, so that those walks become one. This is the move of Theo H.'s n = 12 word
[W-0136](https://superpermutations.com/w/W-0136), read off his selection; the patches are cycles of crossover
options between walks, solved by an integer programme and priced with Halfar's port rule. The rows of 2,692 loops
changed, Q rose by 7,330, and the 1,104 walks became 180, which give 1,002 closed trails instead of 10,272. Each walk
is written as one chain of its closed trails, and the walks and the runs follow each other in a greedy order by
overlap (6,747,787,592 letters). Halfar's rebuild of Jay Pantone's reorder move (`tools/reorder/cutlns2.py`, with
Gurobi) then shortened the word to 6,747,787,515 letters.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

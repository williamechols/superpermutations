# n=13 superpermutation with length 6,747,788,631

Found with Claude Fable 5.2 in Claude Code on November 21 and 22, 2026. It is 2,863 symbols shorter than Jay Pantone's
[6,747,791,494-symbol word](https://superpermutations.com/w/W-0129), the record on the Superpermutation Almanac when
this word was made.

The word is [6747788631.detour](6747788631.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747788631.detour 6747788631.txt
```

The decoded word has 6,747,788,631 letters with no final newline, and its SHA-256 is
`ef6bae8c7fc4a14dc33e468505d15ea0e7dc7f41092a2b3aa4173f52d4de2f03`. Jakub Halfar's `delcheck` (on the word before relabelling) finds all
6,227,020,800 permutations and no letter that can be deleted. A separate streaming bitmap check of the decoded file
also finds all of them.

The word has new closed trails. It is built on the selection of Pantone's word (Halfar's selection N with Pantone's
(7,4) block, inside Pantone's construction), read back from that word. In that selection 1,104 closed walks give
10,272 closed trails. Here walks are joined: a small patch of loops through which many different walks pass gets new
rows, of any length, so that those walks become one. This is the move of Theo H.'s n = 12 word
[W-0136](https://superpermutations.com/w/W-0136), read off his selection; the patches are cycles of crossover
options between walks, solved by an integer programme and priced with Halfar's port rule. The rows of 2,084 loops
changed, Q rose by 6,541 and the walks give 2,136 closed trails. The word is the start plan of the new selection as
Halfar's `plan13n.py` and `applyplan.py` write it. Halfar's rebuild of Jay Pantone's reorder move (tools/reorder/cutlns2.py, with Gurobi) then shortened that word from 6,747,788,676 to 6,747,788,631 letters in ten minutes on one thread.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

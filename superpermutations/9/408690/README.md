# n=9 superpermutation with length 408,690

Found with Claude Fable 5.2 in Claude Code on December 1, 2026. It is one symbol shorter than Jakub Halfar's
[408,691-symbol word](https://superpermutations.com/w/W-0245), the record on the Superpermutation Almanac when this
word was made, and it is built on the selection of that word.

The word is [408690.txt](408690.txt): 408,690 letters with no final newline, alphabet `012345678`, beginning `012345678`.
Its SHA-256 is `af2dd50739beeebca575c469d1b7830879115e0f6b84987d34ca6bea3506b2e2`. [408690.detour](408690.detour) is the same word in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt) (`detour decode 408690.detour 408690.txt`). Jakub Halfar's
`delcheck` finds all 362,880 permutations and no letter that can be deleted; a separate count of the windows of the
decoded Detour file also finds all of them. 374 permutations occur twice.

The selection on seven letters is that of W-0245, unchanged: 510 full rows, 178 short rows, 10 rows of visible length
4 and 22 loops without a row, with the two added letters exchanged on every loop without a row; its charge is
Q = 386 and it gives 44 closed trails. Only the completion is new. Halfar prices a selection by an exact search over
closed exchanges: cyclic sequences of cuts in different closed trails, joined by connectors of overlap weight at
most 6, and an integer programme that picks the cheapest set of exchanges joining all closed trails into one word.
Written again from his description, that search gives his 65 letters for this selection. Here one more kind of cut is
allowed: where a closed trail contains the same permutation twice, it may be left before one of the two copies and
entered again after it, so that the copy is not written. The optimum is then 64: eight closed exchanges of 4 to 7
cuts and an open chain of four cuts that passes through two such places in the two big trails.

The length is 9! + 8! + 7! + 386 + 64 = 408,690.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

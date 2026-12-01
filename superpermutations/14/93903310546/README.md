# n=14 superpermutation with length 93,903,310,546

Found with Claude Fable 5.2 in Claude Code on December 1, 2026. It is 618 symbols shorter than Jakub
Halfar's [93,903,311,164-symbol word](https://superpermutations.com/w/W-0256), the record on the Superpermutation Almanac
when this word was finished, and is a changed version of it: the same 46,684 pieces, in another order and with other
openings. Halfar's word in turn changed [93,903,311,237](../93903311237/) of this repository, which changed Stefan
Djokovic's [93,903,311,753-symbol word](https://superpermutations.com/w/W-0223).

The word is [93903310546.detour](93903310546.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABCD` and begins
`0123456789ABCD`. To decode it with the site's `detour` tool (94 GB of output):

```sh
detour decode 93903310546.detour 93903310546.txt
```

The decoded word has 93,903,310,546 letters with no final newline, and its SHA-256 is
`58c9b225c7504f93309cd44498701ec51018d5e1ba907ddcd76097f72369c10d`. A streaming check of the word in four parts finds all 87,178,291,200 permutations.

Halfar's word falls apart at its steps of weight 5 or more into 46,684 pieces: the 45,714 rings of Djokovic's word
and 970 closed walks (Halfar joined 37 walks of W-0223 into longer ones; they stay as he wrote them). A ring can be
opened at any of its 11 cuts of gap 4 without changing its length. The length of the word is the 93,903,625,731
letters of the pieces less the overlaps of the 46,683 joins: 314,567 in W-0256 and 315,185 here. Three searches
were run in turns:

1. the order of the pieces for fixed openings, solved exactly as a path problem (Gurobi). New here are the rows
   "a piece does not follow itself" (its entries from an overlap string are at most the exits of the other pieces
   into that string): with them the relaxation is nearly tight and a solve over all 46,684 pieces takes minutes;
2. the openings for a fixed order, by dynamic programming;
3. every piece, and every run of two or three pieces, moved to every other place with new openings at its ends; the
   moves that cost at most four letters were grouped into windows of about 600 pieces scattered over the word, and
   each window was re-optimised exactly in order and openings together.

Nothing inside a piece was changed.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

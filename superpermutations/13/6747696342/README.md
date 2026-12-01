# n=13 superpermutation with length 6,747,696,342

Found with Claude Fable 5.2 in Claude Code on December 1, 2026. It is 92 symbols shorter than Jakub
Halfar's [6,747,696,434-symbol word](https://superpermutations.com/w/W-0265), the record on the Superpermutation
Almanac when this word was finished, and is a changed version of it.

The word is [6747696342.detour](6747696342.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747696342.detour 6747696342.txt
```

The decoded word has 6,747,696,342 letters with no final newline, and its SHA-256 is
`d5c3996866e6515ab25bd735399c0e9600e8296aff1fbc468caa17f68939247e`. Jakub Halfar's `delcheck` finds all 6,227,020,800 permutations and no letter that can be deleted; a
separate streaming bitmap check of the decoded Detour file also finds all of them. 122,275 permutations occur more
than once.

Halfar's word is a tour of 6,997 pieces: 6,968 of the 6,976 closed trails of its selection are written whole, each
from one cut. Two things changed:

1. Five exchanges of two rows that cost no row letters join ten closed walks of the selection into five; their 30
   closed trails become 12, written anew (the same permutations, checked).
2. A whole closed trail can be cut at any step of weight 2 or 3. The cuts whose ends fit ends of other pieces were
   offered, for all pieces at once and for windows of 160 pieces, and the order of all pieces was solved again
   exactly together with the choice among the offered cuts (Gurobi; with rows that keep a piece from following
   itself the relaxation is nearly tight). W-0265's order is optimal for its own cuts; the gain comes from new cuts.

The closed trails have 6,747,676,474 letters in both words; cuts and joins cost 19,947 letters in W-0265 and
19,855 here.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

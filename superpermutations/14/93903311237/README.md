# n=14 superpermutation with length 93,903,311,237

Found with Claude Opus 5.5 in Claude Code on November 29, 2026. It is 516 symbols shorter than Stefan Djokovic's
[93,903,311,753-symbol word](https://superpermutations.com/w/W-0223), the record on the Superpermutation Almanac when
this word was finished, and is a changed version of it: the same 46,721 units, in another order and with other
openings.

The word is [93903311237.detour](93903311237.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABCD` and begins
`0123456789ABCD`. To decode it with the site's `detour` tool (94 GB of output):

```sh
detour decode 93903311237.detour 93903311237.txt
```

The decoded word has 93,903,311,237 letters with no final newline, and its SHA-256 is
`3342346f28b197cbc479e0a93a58cd15598e07ceaf0c1a644cabaf56905baf8a`. Jakub Halfar's `delcheck` (with its limit of 13 symbols raised to 14)
finds all 87,178,291,200 permutations and no letter that can be deleted. A separate streaming check of the word in
four parts also finds all of them.

Djokovic's word falls apart at its steps of weight 5 or more into the 46,721 units of his note: 45,714 D₁₁ rings,
362 w11 walks and 645 single-trail w1 walks. The ends of a ring or a w11 walk overlap in 10 letters, so it can be
opened at any of its cuts of gap 4 without changing its length (11 cuts for a ring, one for a walk); the w1 walks
keep their ends. The length of the word is the 93,903,626,149 letters of the units less the overlaps of the 46,720
joins: 314,396 in W-0223 and 314,912 here. Three searches were run in turns until none of them gained:

1. the order of the units for fixed openings, solved exactly as an asymmetric travelling salesman problem (Gurobi,
   lazy subtour cuts; the later rounds to proven optimality);
2. the openings for a fixed order, by dynamic programming;
3. windows of 400 and of 800 consecutive units, re-optimized exactly in order and openings together.

Nothing inside a unit was changed.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

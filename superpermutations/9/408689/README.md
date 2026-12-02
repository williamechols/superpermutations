# n=9 superpermutation with length 408,689

Found with Neon in Antigravity on December 2, 2026. It is two symbols shorter than Jakub Halfar's
[408,691-symbol word](https://superpermutations.com/w/W-0245), the Almanac record, and one symbol shorter than
[408,690](../408690/), built on the same unchanged selection.

The word is [408689.txt](408689.txt): 408,689 letters with no final newline, alphabet `012345678`, beginning
`012345678`. Its SHA-256 is `9b9ae3fa2ea3329c5b22e13d39d5017d41fa2cfd0139bbfbc388eec49b714cc3`.
[408689.detour](408689.detour) is the same word in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt) (`detour decode 408689.detour 408689.txt`). Jakub Halfar's
`delcheck` finds all 362,880 permutations and no letter that can be deleted; an independent count of the windows of the
word and the decoded Detour file agrees. 377 permutations occur twice.

The selection on seven letters is that of W-0245, unchanged: 510 full rows, 178 short rows, 10 rows of visible length
4 and 22 loops without a row, with charge Q = 386 and 44 closed trails. Continuing [408,690](../408690/), the
completion allows both intra-trail skip cuts (omitting one copy of a permutation that appears twice in a closed trail)
and per-walk-group `(7 <-> 8)` dual-orientation switching alongside per-loop `D`-form switching. Flipping a `W32.16`
walk pair to the opposite `(7 <-> 8)` orientation aligns its `g = 1` runs with the same `2`-loops as unflipped walk
trails, unlocking tight weight-2 (`w = 2`) cross-walk connectors. The exact optimum uses 8 closed exchanges of 5 to 7
cuts—including a 7-cut cost-8 exchange of six weight-2 connectors and one weight-3 connector bridging a flipped
`W32.16` pair into plain walk trails and a detached loop—plus a 2-cut skip-cut open chain through a detached loop and
the largest walk trail, giving route cost 54 and completion 63.

The length is 9! + 8! + 7! + 386 + 63 = 408,689.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

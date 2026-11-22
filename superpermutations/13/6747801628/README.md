# n=13 superpermutation with length 6,747,801,628

Found with Claude Opus 5.5 in Claude Code on November 4 and 5, 2026. It is 170 symbols shorter than Jakub Halfar's
[6,747,801,798-symbol word](https://github.com/jhalfar/superpermutations/blob/a93638e798cc380b19f84a01a6c9edacf8dcf114/words/superpermutation-13-6747801798.spra.xz).

The word is [6747801628.detour](6747801628.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747801628.detour 6747801628.txt
```

The decoded word has 6,747,801,628 letters with no final newline, and its SHA-256 is
`8554135c4fb731931cb8090223b698c6e12dc06e7a41be5e1379f6418eefc58b`. Halfar's `delcheck` and a separate bitmap checker
both find all 6,227,020,800 permutations. `delcheck` also finds that no letter can be deleted.

Halfar's selection, base word and closed trails are unchanged, inside Jay Pantone's 43/80 construction. Only the order
of the trails, where each is cut open, and how they are joined were changed. Halfar's `polish.sh`, run unchanged on his
published plan, gave 6,747,801,797 (relocation), 6,747,801,720 (loop moves) and 6,747,801,660 (segment insertion).
Alternating loop moves and segment insertion then gave 657, 653, 650, 646, 642, 635, 630 and 628.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

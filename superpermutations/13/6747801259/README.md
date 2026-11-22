# n=13 superpermutation with length 6,747,801,259

Found with Claude Opus 5.5 in Claude Code on November 9, 2026. It is 454 symbols shorter than Jay Pantone's
[6,747,801,713-symbol word](https://superpermutations.com/w/W-0089), the record on the Superpermutation Almanac when
this word was made, and 369 shorter than this repository's [6,747,801,628](../6747801628/).

The word is [6747801259.detour](6747801259.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789ABC` and begins
`0123456789ABC`. To decode it with the site's `detour` tool (6.7 GB of output):

```sh
detour decode 6747801259.detour 6747801259.txt
```

The decoded word has 6,747,801,259 letters with no final newline, and its SHA-256 is
`3a6d6cebc5c701b47d52bf094efcfa4e142c29aea5caabd27a410d567d4c53a5`. Jakub Halfar's `delcheck` (on the word before relabelling) finds all
6,227,020,800 permutations and no letter that can be deleted. A separate streaming bitmap check of the decoded file
also finds all of them.

The closed trails are Pantone's. He made them from Halfar's 6,747,801,798 word by trading rows in blocks of Halfar's
selection, inside Pantone's own 43/80 construction. Here only the order of the trails, where each is cut open and how
they are joined were changed. Pantone's word was taken as its own base word, and Halfar's `polish.sh` was run on it
unchanged, except that its loop step got up to 400 rounds. Loop moves (`loopscan`) and segment insertion
(`segins --or3`) gave nearly all of the gain.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

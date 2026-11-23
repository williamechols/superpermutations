# n=12 superpermutation with length 522,736,046

Found with Claude Fable 5.2 in Claude Code on November 22, 2026. It is 22 symbols shorter than the
522,736,068-symbol word [W-0157](https://superpermutations.com/w/W-0157), the record on the Superpermutation Almanac
when this word was made and an earlier stage of the same work, and 86 shorter than Jay Pantone's
[522,736,132-symbol word](https://superpermutations.com/w/W-0150), on which both are built: the same selection and
the same closed trails, in another order and with other cuts.

The word is [522736046.detour](522736046.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789AB` and begins
`0123456789AB`. To decode it with the site's `detour` tool (523 MB of output):

```sh
detour decode 522736046.detour 522736046.txt
```

The decoded word has 522,736,046 letters with no final newline, and its SHA-256 is
`2c40a3a15731f00a291d7dffa243d1e2fdcfe33e2e890312b24f2aabef9fcfd1`. Jakub Halfar's `delcheck` (on the word before relabelling) finds all 479,001,600 permutations and no
letter that can be deleted. A separate streaming bitmap check of the decoded file also finds all of them.

Eighteen closed walks of the selection give 9 closed trails each, 162 trails in all. The 9 trails of one walk can
follow each other in a ring at one letter per trail. In Pantone's word these trails stand in 34 runs between other
pieces; here they were taken out and written again as 18 rings. Jakub Halfar's fixed-order pass then chose all cuts
for the new order, and his `polish.sh` (segment insertion, relocation, loop moves) and local kicks
(`segins_ils`) joined the pieces the rings left behind. The selection was read back from Pantone's word and nothing in it was changed.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

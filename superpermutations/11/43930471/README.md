# n=11 superpermutation with length 43,930,471

Found with Claude Fable 5.2 in Claude Code on November 22, 2026. It is 46 symbols shorter than Jay Pantone's
[43,930,517-symbol word](https://superpermutations.com/w/W-0133), the record on the Superpermutation Almanac when
this word was made, and it is built on that word.

The word is [43930471.detour](43930471.detour), in the Superpermutation Almanac's
[Detour format](https://superpermutations.com/format.txt). It uses the alphabet `0123456789A` and begins
`0123456789A`. To decode it with the site's `detour` tool (44 MB of output):

```sh
detour decode 43930471.detour 43930471.txt
```

The decoded word has 43,930,471 letters with no final newline, and its SHA-256 is
`d94316d040a8cb7b11e22c53bfb8da2eab0e0f0f3f340391a0d4c95708600325`. Jakub Halfar's `delcheck` finds all 39,916,800 permutations and no letter that can be deleted. A separate
streaming bitmap check of the decoded file also finds all of them.

The word keeps the 48 fibers of Pantone's word as they are: 48 pieces of 61,051 letters, copied letter for letter.
Only the two cores change. The selection, read back from his word, has 14 closed walks outside the fibers, each
giving 8 closed trails: the 112 big trails of the cores. Twelve of these walks are joined into one walk that gives 2
closed trails: a small patch of loops through which several walks pass gets new rows, of any length, so that those
walks become one. This is the move of Theo H.'s n = 12 word [W-0136](https://superpermutations.com/w/W-0136); the
patches are cycles of crossover options between walks, solved by an integer programme and priced with Halfar's port
rule. The rows of 34 of the 40,320 loops changed and Q rose by 72, for 18 big trails instead of 112.

The word is then put together again: fibers 45 to 48, fibers 1 to 24, the 18 big trails, and fibers 25 to 44, in the
numbering of Pantone's word. Each big trail is cut at a step of weight 2 or 3. The 8 trails of one walk follow each
other in a ring at one letter per trail; the order of the blocks was searched, and for every order all cuts were
chosen exactly by dynamic programming. Cuts and joins cost 1,704 letters, against 1,822 in Pantone's word.

See [NOTICE](NOTICE) for the sources and credits, and [LICENSE](LICENSE) for Apache 2.0.

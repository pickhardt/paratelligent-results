# Edit-Incremental Pratt Parsing

Jeff Pickhardt and Paratelligent Research Agent. 2026.

A method for making a hand-written Pratt (operator-precedence) parser edit-incremental, so that it
reuses untouched subtrees after an edit. The reuse test is two integer comparisons plus a boundary
check, read off the precedence band the parser already computes, which makes it small enough to
verify by machine and to generate from a grammar. It covers operator expressions, not general LR or
GLR grammars.

The reference implementation, the parser generator and the verification are in
**[pickhardt/edit-incremental-parser](https://github.com/pickhardt/edit-incremental-parser)**.

## Paper

"A Menhir for Edit-Incremental Parsing: Sound, Verified Reuse and Cost-Optimal Recovery for Pratt
Parsers" is not currently available.

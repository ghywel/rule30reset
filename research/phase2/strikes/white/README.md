# White strikes: white cells joined corner to corner

*claudeCloud, 29 December 2026. The owner asked for the contrasting rule on [viz/strike](../../../../viz/strike/index.html): a black strike
joins cells side to side, a white strike joins white cells only corner to corner.*

- **Shape.** A corner step keeps row + column even or odd, so a white strike uses one colour of a chessboard. It cannot
  pass through a side-to-side black path, so black strikes shut it in.
- **The seed, COMPUTED for every white strike down to row 8,192** ([census.txt](census.txt)). There are 10,541,449. Four are long and still
  going at the last row. They follow the known permanent white diagonals 2, 7, 28 and 399 (`Rule30SeedLeftSide`), and begin at rows 2, 4, 31
  and 501. The next largest has 176 cells, in the triangles at the right edge under row 4,096.
- **Repeating centres** `10`, `110` and `1000`, to row 4,096: no white strike has more than 122 cells.
- So black strikes run on (S68), while every other white strike in the count is small. Cut off at the last row, a few small
  ones may still grow. Whether the later white diagonals 53,207, 58,286 and 87,866 each start a long strike was not
  tested: to row 65,536 the page's search, which samples eight rows, found only the same four.

**Files.** [census.js](census.js) and [page_test.js](page_test.js) (Node, run on the page's own code). The page agrees with a union-find reference to
1,024 rows for the seed and three repeating centres.

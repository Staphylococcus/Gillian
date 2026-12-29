"use strict";

var x = 1;
/* @tactic assert((1 == 1)) */
x++;

/** @id counted */
function count(n) {
  /* @invariant emp */
  while (n > 0) {
    n--;
  }
  return n;
}
count(1);
/* @tactic assert((1 == 1)) */

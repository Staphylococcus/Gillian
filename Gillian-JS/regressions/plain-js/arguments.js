/* @import ../../runtime/JS2JSIL/Internals.jsil
   @import ../../runtime/JS2JSIL/Init.jsil */

/** @id snapshot
 @pre (a v== #a) * types(#a : Num)
 @post (ret v== #a)
*/
function snapshot(a) {
  "use strict";
  a = 42;
  return arguments[0];
}

/** @id wrongSnapshot
 @pre (a == 7)
 @post (ret == 42)
*/
function wrongSnapshot(a) {
  "use strict";
  a = 42;
  return arguments[0];
}

/** @id outer
 @pre (a v== #a) * types(#a : Num)
 @post (ret v== #a)
*/
function outer(a) {
  /** @id inner */
  function inner(b) {
    "use strict";
    return arguments[0];
  }
  return a;
}

/** @id reassign
 @pre (a == 7)
 @post (ret == 42)
*/
function reassign(a) {
  "use strict";
  a = 42;
  return a;
}

/** @id wrong
 @pre (a == 7)
 @post (ret == 7)
*/
function wrong(a) {
  "use strict";
  a = 42;
  return a;
}

/** @id noArgs
 @pre emp
 @post (ret == 0)
*/
function noArgs() {
  "use strict";
  return arguments.length;
}

/** @id pair
 @pre (a == 7) * (b == undefined)
 @post (ret == undefined)
*/
function pair(a, b) {
  "use strict";
  return arguments.length === 2 ? arguments[1] : 42;
}

/** @id triple
 @pre (a == 1) * (b == 7) * (c == 3)
 @post (ret == 7)
*/
function triple(a, b, c) {
  "use strict";
  return arguments[1];
}

/** @id extra
 @pre emp
 @post (ret == 7)
*/
function extra() {
  "use strict";
  function innerExtra(a) { return arguments[2]; }
  return arguments.length === 0 ? innerExtra(1, 2, 7) : 0;
}

/** @id fewer
 @pre emp
 @post (ret == 1)
*/
function fewer() {
  "use strict";
  function innerFewer(a, b, c) { return arguments.length; }
  return innerFewer(7);
}

/** @id negZero
 @pre (a v== -0)
 @post (ret v== -0)
*/
function negZero(a) {
  "use strict";
  return arguments[0];
}

/** @id nanArg
 @pre (a v== NaN)
 @post (ret v== NaN)
*/
function nanArg(a) {
  "use strict";
  return arguments[0];
}

/** @id wrongZero
 @pre (a v== -0)
 @post (ret v== 0)
*/
function wrongZero(a) {
  "use strict";
  return arguments[0];
}

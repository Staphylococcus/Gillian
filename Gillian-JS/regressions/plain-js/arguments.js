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

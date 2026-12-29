"use strict";

/** @id fallthrough @pre (this == undefined) @post (ret == undefined) */
function fallthrough() {
  var x = 0;
  /* @tactic assert(scope(x: #seen)) [bind: #seen] */
  /* @tactic assert((#seen == 0)) */
}

/** @id wrongFallthrough @pre (this == undefined) @post (ret == undefined) */
function wrongFallthrough() {
  var x = 0;
  /* @tactic assert(scope(x: #seen)) [bind: #seen] */
  /* @tactic assert((#seen == 1)) */
}

/** @id empty @pre (this == undefined) @post (ret == undefined) */
function empty() {
  /* @tactic assert((1 == 1)) */
}

/** @id wrongEmpty @pre (this == undefined) @post (ret == undefined) */
function wrongEmpty() {
  /* @tactic assert((1 == 2)) */
}

/** @id branch @pre (this == undefined) * (b == #b) * types(#b : Bool)
    @post (ret == 0) \/ (ret == 1) */
function branch(b) {
  var x = 0;
  if (b) {
    x = 1;
    /* @tactic assert(scope(x: #seen)) [bind: #seen]; assert((#seen == 1)) */
  }
  return x;
}

/** @id wrongBranch @pre (this == undefined) * (b == #b) * types(#b : Bool)
    @post (ret == 0) \/ (ret == 1) */
function wrongBranch(b) {
  var x = 0;
  if (b) {
    x = 1;
    /* @tactic assert(scope(x: #seen)) [bind: #seen]; assert((#seen == 0)) */
  }
  return x;
}

/** @id loop @pre (this == undefined) @post (ret == 2) */
function loop() {
  var i = 0;
  /* @invariant scope(i: #i) * types(#i : Num) * (is-int #i) * (0 <=# #i) * (#i <=# 2) [bind: #i] */
  while (i < 2) {
    i++;
    /* @tactic assert(scope(i: #seen)) [bind: #seen]; assert((0 <# #seen)) */
  }
  return i;
}

/** @id wrongLoop @pre (this == undefined) @post (ret == 2) */
function wrongLoop() {
  var i = 0;
  /* @invariant scope(i: #i) * types(#i : Num) * (is-int #i) * (0 <=# #i) * (#i <=# 2) [bind: #i] */
  while (i < 2) {
    i++;
    /* @tactic assert(scope(i: #seen)) [bind: #seen]; assert((#seen == 2)) */
  }
  return i;
}

/** @id afterReturn @pre (this == undefined) @post (ret == 42) */
function afterReturn() {
  ;
  return 42;
  /* @tactic assert((1 == 2)) */
}

/** @id switchFallthrough @pre (this == undefined) @post (ret == 2) */
function switchFallthrough() {
  var x = 1;
  switch (x) {
    case 1:
      x = 2;
      /* @tactic assert((1 == 2)) */
    case 2:
      break;
  }
  return x;
}

/** @id switchDirect @pre (this == undefined) @post (ret == 2) */
function switchDirect() {
  var x = 2;
  switch (x) {
    case 1:
      /* @tactic assert((1 == 2)) */
    case 2:
      break;
  }
  return x;
}

/** @id switchDefault @pre (this == undefined) @post (ret == 2) */
function switchDefault() {
  var x = 1;
  switch (x) {
    default:
      x = 2;
      /* @tactic assert((1 == 2)) */
  }
  return x;
}

/** @id boundCall */
function boundCall(f) {
  /* @tactic use_subst [ lbl : (#x: 1) ] */
  f();
}

/** @id boundConstructor */
function boundConstructor(F) {
  /* @tactic use_subst [ lbl : (#x: 1) ] */
  new F();
}

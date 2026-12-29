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

/** @id loop @pre (this == undefined) @post (ret == 1) */
function loop() {
  var i = 0;
  /* @invariant scope(i: #i) * types(#i : Num) * (is-int #i) * (0 <=# #i) * (#i <=# 1) [bind: #i] */
  while (i < 1) {
    i++;
    /* @tactic assert(scope(i: #seen)) [bind: #seen]; assert((#seen == 1)) */
  }
  return i;
}

/** @id wrongLoop @pre (this == undefined) @post (ret == 1) */
function wrongLoop() {
  var i = 0;
  /* @invariant scope(i: #i) * types(#i : Num) * (is-int #i) * (0 <=# #i) * (#i <=# 1) [bind: #i] */
  while (i < 1) {
    i++;
    /* @tactic assert(scope(i: #seen)) [bind: #seen]; assert((#seen == 0)) */
  }
  return i;
}

/** @id afterReturn @pre (this == undefined) @post (ret == 42) */
function afterReturn() {
  ;
  return 42;
  /* @tactic assert((1 == 2)) */
}

"use strict";
/* @import ../../runtime/JS2JSIL/Internals.jsil */

/** @id integerTest
 @pre (x v== #x) * types(#x : Num)
 @post ((ret == true) /\ (is-int #x)) \/ ((ret == false) /\ (! (is-int #x)))
*/
function integerTest(x) { return x % 1 === 0; }

/** @id fractional
 @pre (x v== #x) * types(#x : Num) * (0 <# #x) * (#x <# 0.75)
 @post (ret v== #x)
*/
function fractional(x) { return x % 0.75; }

/** @id negativeRemainder
 @pre (x v== #x) * (y v== #y) * types(#x : Num, #y : Num) *
      (is-int #x) * (is-int #y) * (-9007199254740991 <=# #x) * (#x <# 0) *
      (0 <# #y) * (#y <=# 9007199254740991)
 @post (ret <=# 0) * (! (ret v== 0))
*/
function negativeRemainder(x, y) { return x % y; }

/** @id wrongSign
 @pre (x v== #x) * (y v== #y) * types(#x : Num, #y : Num) *
      (-2 <# #x) * (#x <# 0) * (2 <=# #y) * (#y <=# 4)
 @post (0 <=# ret)
*/
function wrongSign(x, y) { return x % y; }

/** @id integerWrongSign
 @pre (x v== #x) * (y v== #y) * types(#x : Num, #y : Num) *
      (is-int #x) * (is-int #y) * (-8 <=# #x) * (#x <# 0) *
      (1 <# #y) * (#y <=# 4)
 @post (0 <=# ret)
*/
function integerWrongSign(x, y) { return x % y; }

/** @id integerExactMultiple
 @pre (x v== #x) * (y v== #y) * types(#x : Num, #y : Num) *
      (is-int #x) * (is-int #y) * (-8 <=# #x) * (#x <# -7) *
      (1 <# #y) * (#y <=# 2)
 @post (0 <=# ret) * (ret v== -0.0)
*/
function integerExactMultiple(x, y) { return x % y; }

/** @id wrongZero
 @pre (x v== #x) * types(#x : Num) * (is-int #x) * (#x <# 0)
 @post (ret v== 0)
*/
function wrongZero(x) { return x % 1; }

/** @id zeroDivisor
 @pre (x v== #x) * (y v== #y) * types(#x : Num, #y : Num) * (#y == 0)
 @post (! (ret == ret))
*/
function zeroDivisor(x, y) { return x % y; }

/** @id fraction
 @pre (x v== #x) * types(#x : Num) * (0.75 <=# #x) * (#x <# 1.5)
 @post (ret == (#x - 0.75))
*/
function fraction(x) { return x % 0.75; }

/** @id wrongFraction
 @pre (x v== #x) * types(#x : Num) * (0.75 <=# #x) * (#x <# 1.5)
 @post (ret == #x)
*/
function wrongFraction(x) { return x % 0.75; }

/** @id inclusiveUpper
 @pre (x v== #x) * types(#x : Num) * (0.75 <=# #x) * (#x <=# 1.5)
 @post (ret == (#x - 0.75))
*/
function inclusiveUpper(x) { return x % 0.75; }

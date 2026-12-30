"use strict";

/**
  @pred HeaderView(view:Obj; data:List) :
    DataView(view, #buffer, 0, #size) * ArrayBuffer(#buffer, data) *
    (#size == l-len data) * (22 <=# #size) *
    (0 <=# l-nth(data, 0)) * (l-nth(data, 0) <# 256);

  @id readVersion
  @pre (this == undefined) * (view == #view) * HeaderView(#view, #data) * JSInternals()
  @post (ret == l-nth(#data, 0)) * ((ret + 1) <=# 256)
*/
function readVersion(view) {
  /* @tactic assert((typeOf(l-nth(#data, 0)) == Num)) */
  return view.getUint8(0);
}

/**
  @id wrongVersion
  @pre (this == undefined) * (view == #view) * HeaderView(#view, #data) * JSInternals()
  @post (ret == l-nth(#data, 0))
*/
function wrongVersion(view) {
  var version = view.getUint8(0);
  if (version !== 1) {
    /* @tactic assert((l-nth(#data, 0) == 1)) */
  }
  return version;
}

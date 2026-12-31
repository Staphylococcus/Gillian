"use strict";

/**
   @id viewBounds
   @pre (view == #v) * Uint8Array(#v, #buffer, #offset, #length)
   @post Uint8Array(#v, #buffer, #offset, #length) *
         (0 <=# #offset) * (is-int #offset) * (0 <=# #length) * (is-int #length)
 */
function viewBounds(view) {}

/**
   @id sliceAtEnd
   @pre (view == #v) * Uint8Array(#v, #buffer, 0, 3) *
        ArrayBuffer(#buffer, {{ 1, 2, 3 }}) * JSInternals()
   @post Uint8Array(ret, #result, 0, 0) * ArrayBuffer(#result, {{ }})
 */
function sliceAtEnd(view) {
  return view.slice(view.byteLength, view.byteLength);
}

/**
   @id sliceRange
   @pre (view == #v) * Uint8Array(#v, #buffer, 1, 3) *
        ArrayBuffer(#buffer, {{ 0, 1, 2, 3 }}) * JSInternals()
   @post Uint8Array(ret, #result, 0, 2) * ArrayBuffer(#result, {{ 2, 3 }})
 */
function sliceRange(view) {
  return view.slice(1, view.byteLength);
}

/**
   @id fractionalStart
   @pre (view == #v) * Uint8Array(#v, #buffer, 0, 3) *
        ArrayBuffer(#buffer, {{ 1, 2, 3 }}) * JSInternals()
   @post Uint8Array(ret, #result, 0, #size) * ArrayBuffer(#result, #bytes)
 */
function fractionalStart(view) {
  return view.slice(0.5, 2);
}

/**
   @id fractionalEnd
   @pre (view == #v) * Uint8Array(#v, #buffer, 0, 3) *
        ArrayBuffer(#buffer, {{ 1, 2, 3 }}) * JSInternals()
   @post Uint8Array(ret, #result, 0, #size) * ArrayBuffer(#result, #bytes)
 */
function fractionalEnd(view) {
  return view.slice(1, 2.5);
}

/**
   @id reversed
   @pre (view == #v) * Uint8Array(#v, #buffer, 0, 3) *
        ArrayBuffer(#buffer, {{ 1, 2, 3 }}) * JSInternals()
   @post Uint8Array(ret, #result, 0, #size) * ArrayBuffer(#result, #bytes)
 */
function reversed(view) {
  return view.slice(2, 1);
}

/**
   @id dataView
   @pre (view == #v) * Uint8Array(#v, #buffer, #offset, #length) *
        ArrayBuffer(#buffer, #data) * (#bytes == l-sub(#data, #offset, #length)) *
        JSInternals()
   @post DataView(ret, #buffer, #offset, #length) * ArrayBuffer(#buffer, #data)
 */
function dataView(view) {
  return new DataView(view.buffer, view.byteOffset, view.byteLength);
}

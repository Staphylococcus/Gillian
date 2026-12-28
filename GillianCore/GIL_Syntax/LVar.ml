open Allocators

include
  Make_with_prefix
    (Basic ())
    (struct
      let prefix = Names.lvar_prefix
    end)

(* Linked GIL can already contain names from the allocator's namespace.
   Keep reservations local to the operation, including nested verification. *)
module SS = Containers.SS

let reserved = ref SS.empty
let is_reserved name = SS.mem name !reserved

let with_reserved names f =
  let saved = !reserved in
  if SS.is_empty names then f ()
  else (
    reserved := SS.union saved names;
    Fun.protect ~finally:(fun () -> reserved := saved) f)

let next = alloc

let rec alloc () =
  let name = next () in
  if is_reserved name then alloc () else name

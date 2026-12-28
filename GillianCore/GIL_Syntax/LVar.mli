include Allocators.S with type t = string

(** Avoid existing logical names while allocating fresh variables in [f]. *)
val with_reserved : Containers.SS.t -> (unit -> 'a) -> 'a

val is_reserved : string -> bool

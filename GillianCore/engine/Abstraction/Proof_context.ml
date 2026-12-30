type mode = Executable | Total | Partial
type role = Value | Premise | Assertion
type quantifier = Universal | Existential
type bindings = (string * Type.t option) list
type frame = { outer : Expr.t; quantifier : quantifier; bindings : bindings }
type path = { guard : Expr.t; scope : frame list }

let root = { guard = Expr.true_; scope = [] }

let under path condition =
  { path with guard = Expr.BinOp (path.guard, And, condition) }

let bind path quantifier bindings =
  let frame = { outer = path.guard; quantifier; bindings } in
  { guard = Expr.true_; scope = frame :: path.scope }

let close path goal =
  List.fold_left
    (fun goal { outer; bindings; _ } ->
      Expr.BinOp (outer, Impl, ForAll (bindings, goal)))
    goal path.scope

let exclusion path = close path (Expr.UnOp (Not, path.guard))

type domain
type omission
type _ goal =
  | Domain : Expr.t -> domain goal
  | Index : Index_domain.t -> domain goal
  | Omit : omission goal
type necessity = Optional | Required

type 'a request = {
  operation : Expr.t;
  goal : 'a goal;
  path : path;
  mode : mode;
  role : role;
  loc : Location.t option;
  necessity : necessity;
}

type _ outcome =
  | Established : domain outcome
  | Unreachable : 'a outcome
  | Rejected : string -> 'a outcome
  | Unresolved : string -> 'a outcome

type t = { answer : 'a. 'a request -> 'a outcome }
type 'a decision = { request : 'a request; outcome : 'a outcome }

let obligation : type a. a request -> Expr.t =
 fun r ->
  match r.goal with
  | Domain goal -> close r.path (Expr.BinOp (r.path.guard, Impl, goal))
  | Index index ->
      close r.path (Expr.BinOp (r.path.guard, Impl, Index_domain.obligation index))
  | Omit -> exclusion r.path

let ask context request = { request; outcome = context.answer request }

let can_omit : type a. a decision -> bool =
 fun d ->
  match d.outcome with
  | Unreachable -> true
  | _ -> false

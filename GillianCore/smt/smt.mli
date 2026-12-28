open Gil_syntax
module Utf16 : module type of Utf16_encoding

exception SMT_unknown
exception SMT_error of string

(** Terminal-only, serial shutdown of the current solver. On success the owned
    process has been closed and reaped by Simple_smt.stop. A repeated successful
    call is a no-op; a failed close is remembered and re-raised. The original
    solver record stays strongly rooted to prevent its GC finalizer closing it
    again. Solver I/O and reinitialization are rejected after shutdown begins.
    This is not a reset or an old-generation recovery cleanup API. *)
val shutdown_solver : unit -> unit

(** Diagnostic provenance only, active iff GILLIAN_NATIVE_SMT_CONTEXT_DIR is set.
    Original operation arguments are materialized before [f], scoped through
    nested solver calls, and restored on normal or exceptional exit. With the
    environment unset, [make_context] is never called. No formulas/policy change. *)
val with_native_smt_context :
  (unit -> Yojson.Safe.t) -> (unit -> 'a) -> 'a

(** One complete native command AST with ordinary object sharing. Header,
    integrity digests and payload together stay within64KiB. No compression,
    solver call, truncation or overwrite; failure preserves the native error. *)
val save_required_unknown_input :
  string -> query:string -> timeout_ms:string -> phase_selection:int ->
  primary_command:Sexplib.Sexp.t -> Sexplib.Sexp.t list -> Sexplib.Sexp.t list -> bool

(** A process-local production instance latches the first actual raw optional
    UNKNOWN before encoding/I/O, even on failure. This factory exposes fresh
    latches for diagnostic codec tests only. Accurate caller/policy header,
    one complete plain or two-step rank phase3 packet, or an isolated-integral
    phase0/1s packet under 64KiB;
    other policies report
    unavailable and still latch. No solver check or proof authority. *)
val first_optional_unknown_saver : unit ->
  (string -> caller_kind:string -> query:string -> timeout_ms:string -> phase_selection:int ->
   primary_command:Sexplib.Sexp.t -> Sexplib.Sexp.t list -> Sexplib.Sexp.t list -> bool)

(** Load only a bounded, ABI/integrity/shape-checked private required or
    accurately labelled first-optional native input.
    Replay submits the stored sequence once to a fresh solver; its raw status
    is diagnostic only and never proof acceptance. *)
val read_required_unknown_input : string -> Sexplib.Sexp.t list
val replay_required_unknown_input : string -> string

(** Native model together with its originating datatype declarations, retained
    across solver resets and cache hits. *)
type model

(** Read only explicit scalar definitions in the saved model, without
    consulting the solver or completing missing interpretations. *)
val model_scalars :
  model -> Utils.Containers.SS.t -> Literal.t Utils.Containers.StringMap.t

(** Capture the actual command stream for a synchronous solver control. *)
val trace_commands : (unit -> 'a) -> 'a * Sexplib.Sexp.t list

(** Capture each synchronous native command and its actual reply. *)
val trace_command_replies :
  (unit -> 'a) -> 'a * (Sexplib.Sexp.t * Sexplib.Sexp.t) list

(** Release only query encoding, SAT-result and inconclusive-precheck memo
    entries after a complete verification case, including its POST analysis.
    Live models retain their own values and datatype declarations. This does
    not reset the solver, datatype/string identities, policy or proof results. *)
val clear_query_caches : unit -> unit

(** Requested optional query timeout, as a millisecond option string: the
    smaller of [cap] and the configured SMT limit, with configured zero leaving
    [cap] unchanged. This read-only policy value is not a host wallclock timer
    or proof authority. *)
val optional_timeout : int -> string

(** Read-only formatter for the complete existing SMT type environment. *)
val pp_typenv : (string, Type.t) Hashtbl.t Fmt.t

(** The existing ordinary plain PRIMARY command, exposed for source-coupled
    diagnostic checks. Reading or rendering it neither executes a query nor
    changes the solver policy or any JavaScript-facing API. *)
val primary_check_command : Sexplib.Sexp.t
val primary_check_command_text : Sexplib.Sexp.t -> string

(** Read-only structural guard for the retained trace-index witness shape.
    [Some query] is the whole original FS plus one positive1 candidate equality,
    using the same original Number expression and all existing Gamma entries.
    [None] means the guard declines (including an already-present candidate).
    No facts/types/aliases are invented in the original state. This constructs
    a search candidate; it does not establish SAT, UNSAT or a proof. *)
val positive_trace_index_witness_query :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> Expr.Set.t option

(** One optional native attempt on that complete strengthened query, requesting
    [optional_timeout 1000] with phase selection 3. This option is not a separate
    protocol wallclock timer. Only actual validated SAT returns [Some model].
    [None] also covers
    guard decline, strengthened-query UNSAT and UNKNOWN; it proves nothing
    about UNSAT of the original FS. Other solver/model errors propagate. The
    original FS/Gamma and required fallback/error/cache policies are unchanged;
    no result is published under a candidate cache key by this helper. *)
val positive_trace_index_model :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Optional complete-query index witness. Only validated native SAT returns a
    model; declined, UNSAT or UNKNOWN guesses retain the required fallback.
    This helper neither changes the caller FS/Gamma nor populates its cache. *)
val formatted_index_model :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** One finite candidate for a typed Number used by a formatter or integer conversion, compared
    directly to a literal or by a finite subtraction chain equal to zero.
    The entire original FS and Gamma remain; the added
    ValueEqual is a search hint, not a consequence (especially for signed zero).
    Up to eight originally integral Number roles can receive coherent natural
    candidates from their evaluable finite original bounds, including negated
    comparisons for candidate choice only, retaining every full
    constraint and existing raw pin. Unsupported/contradictory completion keeps
    the original one-pin attempt. Roles are assigned once; name order can
    conservatively abandon a feasible multi-role completion. This is not a
    constraint solver. Declines ambiguous/existing literal bit pins. *)
val literal_formatter_witness_query :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> Expr.Set.t option

(** One optional native complete-query attempt under the existing phase0
    preprocessing pipeline and the same total1s cap. Only validated SAT succeeds;
    UNSAT/UNKNOWN/decline prove nothing about the original query. No cache or
    caller state is changed; other solver/model errors still propagate. *)
val literal_formatter_model :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Exactly one Number-typed role with a positive IsInt atom, with no other free uses
    beyond standalone integer/type atoms, may receive a raw+0 candidate. Every
    original FS atom and Gamma binding is retained. Pure AST eligibility only;
    aliases/bounds/compound/negative uses and multiple roles decline. *)
val isolated_integral_witness_query :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> Expr.Set.t option

(** Same full-query phase0/1s model validation as the formatter attempt. Only
    native SAT returns a model; UNSAT/UNKNOWN leaves the required fallback. *)
val isolated_integral_model :
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Native Z3 phase policy controls search order only. Default 3 matches Z3; an
    explicit override is useful for exact solver-defect reproductions. *)
val exec_sat :
  ?caller_kind:string ->
  ?phase_selection:int ->
  Expr.Set.t ->
  (string, Type.t) Hashtbl.t ->
  model option

(** True only for native UNSAT. SAT or unknown is inconclusive and returns
    false; it must not be used as a SAT/branch-feasibility decision. Other
    solver errors, including invalid models, propagate. An inconclusive optional
    attempt is remembered only to avoid repeating it; it is never stored as a
    SAT/UNSAT decision or used by required queries. Actual cached decisions take
    precedence. Each optional search is capped at five seconds and the SMT
    limit. *)
(* Caller labels are diagnostic only; native formulas, policies and caches
   are independent of them. Native result logs join the actual dump filename. *)
val proves_unsat : ?caller_kind:string -> Expr.Set.t -> (string, Type.t) Hashtbl.t -> bool

(** As [proves_unsat] on [premises] plus [piece]. Only the current failed
    goal can select the two-step rank strategy, never a shared premise. *)
val proves_numeric_piece_unsat :
  kind:[ `Entailment | `Rank_case ] -> piece:Expr.t ->
  Expr.Set.t -> (string, Type.t) Hashtbl.t -> bool

(** Validate the complete trimmed-counter candidate independently of
    earlier witness searches. A failed guess does not establish UNSAT. *)
val trimmed_counter_model : Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Existing optional complete-query seed, exposed for native submission/model
    controls. A rejected or unknown guess never decides the original query. *)
val seeded_model : Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Complete-query satisfiability, with bounded existential witness searches for
    eligible UTF-16/Number queries. Before any witness search, a total-mode
    mixed UTF-16/Number query first runs a sufficient native UNSAT precheck on a
    proper nonempty unchanged numeric subset of the original top-level
    expressions; a native UNSAT answer for that subset proves the whole
    conjunction unsatisfiable and returns None without executing the complete
    mixed query. A numeric SAT/unknown answer proves nothing about feasibility
    and falls through to the pre-existing complete-query path unchanged. A
    validated full-query model is a witness; numeric index identities are added
    only after a native UNSAT proof from original integrality facts. The
    required query retains every original fact; failed optional attempts retain
    its original unknown/error policy. No guess or unproved identity replaces
    symbolic-state facts. *)
val check_sat : Expr.Set.t -> (string, Type.t) Hashtbl.t -> model option

(** Boolean view of [check_sat], including the same cache and witness search. *)
val is_sat : Expr.Set.t -> (string, Type.t) Hashtbl.t -> bool

val lift_model :
  model ->
  (string, Type.t) Hashtbl.t ->
  (string -> Expr.t -> unit) ->
  Expr.Set.t ->
  unit

val pp_sexp : Sexplib.Sexp.t Fmt.t
val pp_model : model Fmt.t

open Containers

type t = {
  identity : Total_cases.identity;
  diagnostic : Gillian_result.Error.analysis_failure;
  bindings : (string * Literal.t option) list;
}

let project ~requested slot =
  if SS.is_empty requested then None
  else
    match Total_cases.verdict slot with
    | Unproved { diagnostic; model } ->
        let values =
          match model with
          | None -> StringMap.empty
          | Some model -> Smt.model_scalars model requested
        in
        let bindings =
          SS.elements requested
          |> List.map (fun name -> (name, StringMap.find_opt name values))
        in
        Some { identity = slot.identity; diagnostic; bindings }
    | Proved | Vacuously_proved _ | Unknown _ -> None

let bindings_to_yojson witness =
  let tagged typ value = `Assoc [ ("type", `String typ); ("value", value) ] in
  let units xs = `List (List.map (fun x -> `Int x) xs) in
  let encode (value : Literal.t option) =
    match value with
    | None -> `Assoc [ ("type", `String "unavailable") ]
    | Some (Int n) -> tagged "integer" (`String (Z.to_string n))
    | Some (Num n) ->
        tagged "number"
          (`String (Printf.sprintf "%016Lx" (Int64.bits_of_float n)))
    | Some (Bool b) -> tagged "boolean" (`Bool b)
    | Some (String s) ->
        tagged "bytes"
          (units (List.init (String.length s) (fun i -> Char.code s.[i])))
    | Some (Utf16String s) ->
        tagged "utf16" (units (Utf16.code_units (Utf16.to_canonical s)))
    | Some _ -> invalid_arg "Non-scalar witness"
  in
  `Assoc (List.map (fun (name, value) -> (name, encode value)) witness.bindings)

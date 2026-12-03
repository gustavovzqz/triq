From Stdlib Require Import List Nat.
From Triq Require Export LanguagesCommon.
From Triq.string_lang Require StringLang.
From Triq Require Import StringMacro.
Import ListNotations.

Definition string := StringLang.string.
Definition state := StringLang.state.
Definition empty := StringLang.empty.
Definition snapshot := StringLang.snapshot.

(** [MACRO m args output] lê os argumentos no estado anterior ao passo
    e escreve somente a variável de saída. *)

Inductive statement : Type :=
| APPEND : nat -> variable -> statement
| DEL : variable -> statement
| IF_ENDS_GOTO : variable -> nat -> label -> statement
| MACRO : macro -> list variable -> variable -> statement.
 
Inductive instruction : Type :=
| Instr : option label -> statement -> instruction.

Definition program := list instruction.

(** Cada chamada fornece exatamente as entradas previstas pela macro.

    Não será usado na prova de Nat -> StringMacrosLang mas pode ser útil depois *)


Definition well_formed_statement (s : statement) : Prop :=
  match s with
  | MACRO m args _ => length args = n_input m
  | _ => True
  end.

Definition well_formed_program (p : program) : Prop :=
  Forall (fun i =>
    match i with Instr _ s => well_formed_statement s end) p.


(* map st args -> transforma lista de variáveis em lista de valores
   f -> obtenho a saída da função que a macro implementa 
   *)
   
Definition call_macro (f : list string -> string)
    (args : list variable) (output : variable) (st : state) : state :=
  StringLang.update st output (f (map st args)).

Definition eq_inst_label (instr : instruction) (lbl : option label) : bool :=
  match instr with Instr opt_lbl _ => eqb_opt_lbl opt_lbl lbl end.

Fixpoint get_labeled_instr (p : program) (lbl : label) : nat :=
  match p with
  | [] => 0
  | instr :: rest =>
      if eq_inst_label instr (Some lbl) then 0
      else S (get_labeled_instr rest lbl)
  end.

Definition next_step (p : program) (snap : snapshot) : snapshot :=
  match snap with
  | StringLang.SNAP pc st =>
      match nth_error p pc with
      | Some (Instr _ (APPEND c v)) =>
          StringLang.SNAP (S pc) (StringLang.append c st v)
      | Some (Instr _ (DEL v)) =>
          StringLang.SNAP (S pc) (StringLang.del st v)
      | Some (Instr _ (IF_ENDS_GOTO v c lbl)) =>
          if StringLang.ends_with (st v) c
          then StringLang.SNAP (get_labeled_instr p lbl) st
          else StringLang.SNAP (S pc) st
      | Some (Instr _ (MACRO m args output)) =>
          StringLang.SNAP (S pc)
            (call_macro (macro_function m) args output st)
      | None => StringLang.SNAP pc st
      end
  end.

Fixpoint compute_program (p : program) (snap : snapshot) (steps : nat) : snapshot :=
  match steps with
  | 0 => snap
  | S n => next_step p (compute_program p snap n)
  end.

Definition HALT (st : state) (p : program) (steps : nat) : Prop :=
  match compute_program p (StringLang.SNAP 0 st) steps with
  | StringLang.SNAP pc _ => pc = length p
  end.

Definition get_state (p : program) (steps : nat) : state :=
  match compute_program p (StringLang.SNAP 0 empty) steps with
  | StringLang.SNAP _ st => st
  end.

Definition split_snap (snap : snapshot) : nat * state :=
  match snap with StringLang.SNAP pc st => (pc, st) end.

Definition get (output : variable) (p : program)
    (input : string) (steps : nat) : string :=
  match compute_program p
      (StringLang.SNAP 0 (StringLang.create_state input)) steps with
  | StringLang.SNAP _ st => st output
  end.

Definition partially_computable_by_p
    (f : string -> option string) (p : program) : Prop :=
  forall input,
    (f input = None -> forall steps,
      ~ HALT (StringLang.create_state input) p steps) /\
    (f input <> None -> exists steps,
      HALT (StringLang.create_state input) p steps /\
      Some (get Y p input steps) = f input).

Definition partially_computable (f : string -> option string) : Prop :=
  exists p, partially_computable_by_p f p.


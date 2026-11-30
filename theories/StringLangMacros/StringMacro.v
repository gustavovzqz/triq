(** Macros são programas de StringLang; suas propriedades ficam separadas. *)
From Stdlib Require Import List.
From Triq Require Import LanguagesCommon StringUtils.
From Triq.string_lang Require StringLang.
Import ListNotations.

(* Uma macro é um programa *)

Definition macro : Type := StringLang.program.

(* Poderia colocar as condições diretamente no tipo. Será que compensa? *)

(** Saída em Z z_shift; entradas nas próximas n_input posições. *)
Definition input_values (z_shift n_input : nat) (st : StringLang.state)
    : list StringLang.string :=
  map (fun i => st (Z (z_shift + S i))) (seq 0 n_input).

Definition precondition (z_shift n_input n_aux : nat)
    (st : StringLang.state) : Prop :=
  st (Z z_shift) = [] /\
  forall k, z_shift + n_input < k <= z_shift + n_input + n_aux ->
    st (Z k) = [].

(** Restrições estruturais da macro, independentes da função calculada. *)
Definition macro_restrictions (p : macro)
    (z_shift l_shift n_input n_aux n_labels max_char : nat) : Prop :=

  (* Todas as variáveis que ocorrem na macro são Z (auxiliares) *)
  (forall o s, In (StringLang.Instr o s) p ->
    exists k, statement_variable s = Z k) /\

  (* Todos os índices de variável estão no range [z_shift, z_shift + n_input + n_aux]*)
  (forall o s k, In (StringLang.Instr o s) p ->
    statement_variable s = Z k ->
    z_shift <= k /\ k <= z_shift + n_input + n_aux) /\
  
  (* Todos os índices de labels estão no range [l_shift, l_shift + n_labels]*)
  (forall s k, In (StringLang.Instr (Some (A k)) s) p ->
    l_shift <= k /\ k < l_shift + n_labels) /\

  (* O programa só usa caracteres <= max_+char*)
  StringLang.program_over p max_char /\

  (* Todos os GOTOs são internos *)
  (forall o v c l,
    In (StringLang.Instr o (StringLang.IF_ENDS_GOTO v c l)) p ->
    has_labeled_instr p l = true).

(** O programa termina e produz [f] para toda entrada que satisfaz
    a condição inicial de sua área de trabalho. *)
Definition implements (p : macro) (z_shift n_input n_aux : nat)
    (f : list StringLang.string -> StringLang.string) : Prop :=
  forall initial_state,
    precondition z_shift n_input n_aux initial_state ->
    exists steps final_state,
      StringLang.compute_program p (StringLang.SNAP 0 initial_state) steps =
        StringLang.SNAP (length p) final_state /\
      final_state (Z z_shift) = f (input_values z_shift n_input initial_state).

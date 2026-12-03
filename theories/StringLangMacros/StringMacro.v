(** Uma macro contém um programa de StringLang e provas de seu contrato. *)
From Stdlib Require Import List.
From Triq Require Import LanguagesCommon StringUtils.
From Triq.string_lang Require StringLang.
Import ListNotations.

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
Definition macro_restrictions (p : StringLang.program)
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
Definition implements (p : StringLang.program) (z_shift n_input n_aux : nat)
    (f : list StringLang.string -> StringLang.string) : Prop :=
  forall initial_state,
    precondition z_shift n_input n_aux initial_state ->
    exists steps final_state,
      StringLang.compute_program p (StringLang.SNAP 0 initial_state) steps =
        StringLang.SNAP (length p) final_state /\
      final_state (Z z_shift) = f (input_values z_shift n_input initial_state).

(** Uma [macro] é um programa isolado com área de trabalho delimitada.
    [restrictions] garante que o corpo usa apenas suas variáveis e labels,
    e que seus GOTOs são internos. [correct] garante que, para qualquer estado
    com saída e auxiliares vazios, o programa termina e escreve na saída
    [macro_function] aplicada aos valores iniciais das entradas. As auxiliares
    não precisam estar vazias ao final da execução. *)

Record macro : Type := {
  body : StringLang.program;
  z_shift : nat;
  l_shift : nat;
  n_input : nat;
  n_aux : nat;
  n_labels : nat;
  max_char : nat;
  macro_function : list StringLang.string -> StringLang.string;
  restrictions : macro_restrictions body
    z_shift l_shift n_input n_aux n_labels max_char;
  correct : implements body z_shift n_input n_aux macro_function
}.

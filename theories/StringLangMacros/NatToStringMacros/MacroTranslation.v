From Stdlib Require Import List.
From Triq Require Import NatLang LanguagesUtils StringMacro StringMacrosLang.
From Triq.string_lang Require StringLang.
Import ListNotations.


Fixpoint translate_if_tests (v : variable) (target : label)
    (char : nat) : StringMacrosLang.program :=
  match char with
  | 0 => [StringMacrosLang.Instr None
             (StringMacrosLang.IF_ENDS_GOTO v 0 target)]
  | S n => StringMacrosLang.Instr None
             (StringMacrosLang.IF_ENDS_GOTO v (S n) target)
           :: translate_if_tests v target n
  end.

Definition translate_instruction
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (max_char : nat)
    (instr : NatLang.instruction) : StringMacrosLang.program :=
  match instr with
  | NatLang.Instr lbl (NatLang.INCR v) =>
      [StringMacrosLang.Instr lbl
        (StringMacrosLang.MACRO incr_macro incr_function (v :: nil) v)]
  | NatLang.Instr lbl (NatLang.DECR v) =>
      [StringMacrosLang.Instr lbl
        (StringMacrosLang.MACRO decr_macro decr_function (v :: nil) v)]
  | NatLang.Instr lbl (NatLang.IF_GOTO v target) =>
      match translate_if_tests v target max_char with
      | [] => []
      | StringMacrosLang.Instr _ stmt :: rest =>
          StringMacrosLang.Instr lbl stmt :: rest
      end
  end.

Definition translate
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (max_char : nat) (p : NatLang.program) : StringMacrosLang.program :=
  flat_map (translate_instruction incr_macro decr_macro
    incr_function decr_function max_char) p.

Definition translated_position
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (max_char : nat) (p : NatLang.program) (pc : nat) : nat :=
  length (translate incr_macro decr_macro incr_function decr_function
    max_char (firstn pc p)).

Definition related
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (p : NatLang.program) (max_char : nat)
    (nat_snap : NatLang.snapshot) (str_snap : StringMacrosLang.snapshot) : Prop :=
  match nat_snap, str_snap with
  | NatLang.SNAP pc_nat st_nat, StringLang.SNAP pc_str st_str =>
      pc_str = translated_position incr_macro decr_macro
        incr_function decr_function max_char p pc_nat /\
      forall v, st_str v = nat_to_string (st_nat v) max_char
  end.

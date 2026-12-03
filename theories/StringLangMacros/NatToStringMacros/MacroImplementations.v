From Stdlib Require Import List.
From Triq Require Import NatLang LanguagesUtils StringMacro StringMacrosLang.
From Triq.string_lang Require StringLang.
From Stdlib Require Import Lia.
Import ListNotations.

(* Exemplo mínimo: o programa vazio devolve a saída inicial (que é []). *)

Definition empty_function (_ : list StringLang.string) : StringLang.string := [].

Definition empty_macro_body : StringLang.program := [].

Lemma empty_restrictions :
  macro_restrictions empty_macro_body 0 0 0 0 0 0.
Proof.
    unfold macro_restrictions. 
    unfold empty_macro_body in *. intros.
    repeat split; (auto; try lia; contradiction).
Qed.

Lemma empty_correct :
  implements empty_macro_body 0 0 0 empty_function.
Proof.
    unfold implements, empty_macro_body, empty_function.
    intros. exists 0, initial_state. unfold precondition in H.
    destruct H. simpl. auto.
Qed.

Definition empty_macro : macro :=
  {| body := @nil StringLang.instruction;
     z_shift := 0;
     l_shift := 0;
     n_input := 0;
     n_aux := 0;
     n_labels := 0;
     max_char := 0;
     macro_function := empty_function;
     restrictions := empty_restrictions;
     correct := empty_correct |}.




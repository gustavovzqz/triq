(* From Stdlib Require Import List Lia.
Import ListNotations.
From Triq Require Import NatLang LanguagesUtils StringMacro StringMacrosLang
  MacroTranslation.
From Triq.string_lang Require StringLang.


Lemma translated_instruction_at : forall im dm fi fd max_char p pc instr,
  nth_error p pc = Some instr ->
  exists suffix,
    translate im dm fi fd max_char p =
      translate im dm fi fd max_char (firstn pc p) ++
      translate_instruction im dm fi fd max_char instr ++ suffix.
Proof.
  intros im dm fi fd max_char p.
  induction p as [|h t IH]; intros [|pc] instr H; simpl in H.
  - discriminate.
  - discriminate.
  - inversion H; subst. exists (translate im dm fi fd max_char t).
    reflexivity.
  - destruct (IH pc instr H) as [suffix E].
    exists suffix. simpl. rewrite E. rewrite app_assoc. reflexivity.
Qed.

Lemma translated_position_next : forall im dm fi fd max_char p pc instr,
  nth_error p pc = Some instr ->
  translated_position im dm fi fd max_char p (S pc) =
    translated_position im dm fi fd max_char p pc +
    length (translate_instruction im dm fi fd max_char instr).
Proof.
  intros im dm fi fd max_char p pc instr H.
  unfold translated_position.
  replace (S pc) with (pc + 1) by lia.
  rewrite (firstn_S_nth_error _ _ _ _ H).
  unfold translate at 1. rewrite flat_map_app. simpl.
  rewrite app_nil_r, length_app. reflexivity.
Qed.

Lemma if_tests_no_label : forall v target max_char q lbl,
  StringMacrosLang.get_labeled_instr
    (translate_if_tests v target max_char ++ q) lbl =
  length (translate_if_tests v target max_char) +
    StringMacrosLang.get_labeled_instr q lbl.
Proof.
  intros v target max_char. induction max_char as [|n IH]; intros q lbl.
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma translated_position_cons : forall im dm fi fd max_char h t pc,
  translated_position im dm fi fd max_char (h :: t) (S pc) =
  length (translate_instruction im dm fi fd max_char h) +
    translated_position im dm fi fd max_char t pc.
Proof.
  intros. unfold translated_position. simpl. rewrite length_app. lia.
Qed.

(** As labels auxiliares não são introduzidas, cada label original aponta
    para o início do bloco da instrução correspondente. *)
Lemma translated_label_position : forall im dm fi fd max_char p target,
  StringMacrosLang.get_labeled_instr
    (translate im dm fi fd max_char p) target =
  translated_position im dm fi fd max_char p
    (NatLang.get_labeled_instr p target).
Proof.
  intros im dm fi fd max_char p.
  induction p as [|[opt stmt] t IH]; intro target.
  - reflexivity.
  - destruct stmt as [v|v|v dest];
      try (destruct max_char as [|max_char]);
      simpl;
      destruct (eqb_opt_lbl opt (Some target)) eqn:E;
      simpl; try reflexivity;
      try (rewrite if_tests_no_label);
      rewrite translated_position_cons; simpl; rewrite IH; lia.
Qed.

Lemma compute_program_add : forall p snap n m,
  StringMacrosLang.compute_program p snap (n + m) =
  StringMacrosLang.compute_program p
    (StringMacrosLang.compute_program p snap n) m.
Proof.
  intros p snap n m. induction m as [|m IH].
  - replace (n + 0) with n by lia. reflexivity.
  - replace (n + S m) with (S (n + m)) by lia. simpl. rewrite IH. reflexivity.
Qed.

Lemma run_if_skip : forall im dm fi fd max_char lbl v target p h t st,
  p = h ++ translate_instruction im dm fi fd max_char
    (NatLang.Instr lbl (NatLang.IF_GOTO v target)) ++ t ->
  st v = [] ->
  StringMacrosLang.compute_program p
    (StringLang.SNAP (length h) st) (S max_char) =
    StringLang.SNAP
      (length h + length (translate_instruction im dm fi fd max_char
        (NatLang.Instr lbl (NatLang.IF_GOTO v target)))) st.
Proof.
  intros im dm fi fd max_char.
  induction max_char as [|n IH]; intros lbl v target p h t st Hp Hz.
  - subst p. simpl. unfold StringMacrosLang.next_step.
    rewrite nth_error_app2 by lia.
    replace (length h - length h) with 0 by lia.
    simpl. rewrite Hz. unfold StringLang.ends_with. simpl. f_equal. lia.
  - assert (Hblock : translate_instruction im dm fi fd (S n)
        (NatLang.Instr lbl (NatLang.IF_GOTO v target)) =
      StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target) ::
      translate_instruction im dm fi fd n
        (NatLang.Instr None (NatLang.IF_GOTO v target))) by
      (destruct n; reflexivity).
    rewrite Hblock in Hp.
    rewrite Hblock. simpl length.
    replace (S (S n)) with (1 + S n) by lia.
    rewrite compute_program_add.
    change (StringMacrosLang.compute_program p
      (StringLang.SNAP (length h) st) 1) with
      (StringMacrosLang.next_step p (StringLang.SNAP (length h) st)).
    assert (Hinst : nth_error p (length h) =
      Some (StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target))).
    { rewrite Hp, nth_error_app2 by lia.
      replace (length h - length h) with 0 by lia. reflexivity. }
    unfold StringMacrosLang.next_step. rewrite Hinst.
    rewrite Hz. cbn [StringLang.ends_with].
    replace (S (length h)) with
      (length (h ++ [StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target)])) by
      (rewrite length_app; simpl; lia).
    rewrite (IH None v target p
      (h ++ [StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target)]) t st).
    + rewrite length_app. simpl. f_equal. lia.
    + rewrite Hp. repeat rewrite <- app_assoc. simpl. reflexivity.
    + exact Hz.
Qed.


Lemma run_if_hit : forall im dm fi fd max_char lbl v target p h t st char rest,
  p = h ++ translate_instruction im dm fi fd max_char
    (NatLang.Instr lbl (NatLang.IF_GOTO v target)) ++ t ->
  char <= max_char ->
  st v = char :: rest ->
  exists steps,
    StringMacrosLang.compute_program p
      (StringLang.SNAP (length h) st) steps =
      StringLang.SNAP (StringMacrosLang.get_labeled_instr p target) st.
Proof.
  intros im dm fi fd max_char.
  induction max_char as [|n IH]; intros lbl v target p h t st char rest Hp Hle Hv.
  - assert (char = 0) by lia. subst char. exists 1.
    subst p. simpl. unfold StringMacrosLang.next_step.
    rewrite nth_error_app2 by lia.
    replace (length h - length h) with 0 by lia.
    simpl. rewrite Hv. simpl. reflexivity.
  - assert (Hblock : translate_instruction im dm fi fd (S n)
        (NatLang.Instr lbl (NatLang.IF_GOTO v target)) =
      StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target) ::
      translate_instruction im dm fi fd n
        (NatLang.Instr None (NatLang.IF_GOTO v target))) by
      (destruct n; reflexivity).
    rewrite Hblock in Hp.
    assert (Hinst : nth_error p (length h) =
      Some (StringMacrosLang.Instr lbl
        (StringMacrosLang.IF_ENDS_GOTO v (S n) target))).
    { rewrite Hp, nth_error_app2 by lia.
      replace (length h - length h) with 0 by lia. reflexivity. }
    destruct (PeanoNat.Nat.eq_dec char (S n)) as [Heq|Hneq].
    + subst char. exists 1. simpl. unfold StringMacrosLang.next_step.
      rewrite Hinst, Hv. simpl. rewrite PeanoNat.Nat.eqb_refl. reflexivity.
    + assert (Hsmall : char <= n) by lia.
      assert (Hp' : p =
        (h ++ [StringMacrosLang.Instr lbl
          (StringMacrosLang.IF_ENDS_GOTO v (S n) target)]) ++
        translate_instruction im dm fi fd n
          (NatLang.Instr None (NatLang.IF_GOTO v target)) ++ t).
      { rewrite Hp. repeat rewrite <- app_assoc. simpl. reflexivity. }
      destruct (IH None v target p
        (h ++ [StringMacrosLang.Instr lbl
          (StringMacrosLang.IF_ENDS_GOTO v (S n) target)])
        t st char rest Hp' Hsmall Hv) as [steps Hsteps].
      exists (1 + steps). rewrite compute_program_add.
      change (StringMacrosLang.compute_program p
        (StringLang.SNAP (length h) st) 1) with
        (StringMacrosLang.next_step p (StringLang.SNAP (length h) st)).
      unfold StringMacrosLang.next_step. rewrite Hinst, Hv.
      assert (Hfalse : (PeanoNat.Nat.eqb char (S n)) = false).
      { apply PeanoNat.Nat.eqb_neq. lia. }
      simpl. rewrite Hfalse.
      replace (S (length h)) with
        (length (h ++ [StringMacrosLang.Instr lbl
          (StringMacrosLang.IF_ENDS_GOTO v (S n) target)])) by
        (rewrite length_app; simpl; lia).
      exact Hsteps.
Qed.

Lemma nat_to_string_over : forall n max_char,
  StringLang.string_over (nat_to_string n max_char) max_char.
Proof.
  induction n as [|n IH]; intro max_char; simpl.
  - exact I.
  - apply incr_string_over. exact (IH max_char).
Qed.

Lemma translated_if_step : forall
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (p : NatLang.program) max_char pc st_nat st_str lbl v target pc_str,
  nth_error p pc = Some (NatLang.Instr lbl (NatLang.IF_GOTO v target)) ->
  related incr_macro decr_macro incr_function decr_function p max_char
    (NatLang.SNAP pc st_nat) (StringLang.SNAP pc_str st_str) ->
  exists str_steps,
    related incr_macro decr_macro incr_function decr_function p max_char
      (NatLang.next_step p (NatLang.SNAP pc st_nat))
      (StringMacrosLang.compute_program
        (translate incr_macro decr_macro incr_function decr_function max_char p)
        (StringLang.SNAP pc_str st_str) str_steps).
Proof.
  intros im dm fi fd p max_char pc st_nat st_str lbl v target pc_str
    E [Hpos Hstate].
  destruct (translated_instruction_at im dm fi fd max_char p pc
    (NatLang.Instr lbl (NatLang.IF_GOTO v target)) E)
    as [suffix Htranslate].
  destruct (st_nat v) as [|n] eqn:Hvalue.
  - assert (Hz : st_str v = []).
    { rewrite Hstate, Hvalue. reflexivity. }
    pose proof (run_if_skip im dm fi fd max_char lbl v target
      (translate im dm fi fd max_char p)
      (translate im dm fi fd max_char (firstn pc p)) suffix st_str
      Htranslate Hz) as Hrun.
    exists (S max_char). rewrite Hpos.
    unfold translated_position at 1. rewrite Hrun.
    unfold NatLang.next_step. rewrite E, Hvalue. simpl.
    split.
    + replace (pc + 1) with (S pc) by lia.
      rewrite (translated_position_next im dm fi fd max_char p pc _ E).
      reflexivity.
    + exact Hstate.
  - destruct (incr_string_not_empty (nat_to_string n max_char) max_char)
      as [char [rest Hsplit]].
    assert (Hv : st_str v = char :: rest).
    { rewrite Hstate, Hvalue. simpl. exact Hsplit. }
    assert (Hchar : char <= max_char).
    { pose proof (nat_to_string_over (S n) max_char) as Hover.
      simpl in Hover. rewrite Hsplit in Hover. simpl in Hover.
      exact (proj1 Hover). }
    destruct (run_if_hit im dm fi fd max_char lbl v target
      (translate im dm fi fd max_char p)
      (translate im dm fi fd max_char (firstn pc p)) suffix st_str
      char rest Htranslate Hchar Hv) as [steps Hrun].
    exists steps. rewrite Hpos.
    unfold translated_position at 1. rewrite Hrun.
    unfold NatLang.next_step. rewrite E, Hvalue. simpl.
    split.
    + apply translated_label_position.
    + exact Hstate.
Qed.

Lemma translated_step : forall
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (p : NatLang.program) max_char nat_snap str_snap,
  implements incr_macro 0 1 0 incr_function ->
  implements decr_macro 0 1 0 decr_function ->
  (forall n, incr_function [nat_to_string n max_char] =
    nat_to_string (S n) max_char) ->
  (forall n, decr_function [nat_to_string n max_char] =
    nat_to_string (n - 1) max_char) ->
  related incr_macro decr_macro incr_function decr_function p max_char
    nat_snap str_snap ->
  exists str_steps,
    related incr_macro decr_macro incr_function decr_function p max_char
      (NatLang.next_step p nat_snap)
      (StringMacrosLang.compute_program
        (translate incr_macro decr_macro incr_function decr_function max_char p)
        str_snap str_steps).
Proof.
  intros im dm fi fd p max_char [pc st_nat] [pc_str st_str]
    _ _ Hinc Hdec [Hpos Hstate].
  destruct (nth_error p pc) as [[lbl stmt]|] eqn:E.
  - destruct stmt as [v|v|v target].
    + destruct (translated_instruction_at im dm fi fd max_char p pc
        (NatLang.Instr lbl (NatLang.INCR v)) E) as [suffix Htranslate].
      assert (Hinst : nth_error (translate im dm fi fd max_char p) pc_str =
        Some (StringMacrosLang.Instr lbl
          (StringMacrosLang.MACRO im fi (v :: nil) v))).
      { rewrite Htranslate, Hpos. unfold translated_position.
        rewrite nth_error_app2 by lia.
        replace (length (translate im dm fi fd max_char (firstn pc p)) -
          length (translate im dm fi fd max_char (firstn pc p))) with 0 by lia.
        reflexivity. }
      exists 1. simpl. unfold StringMacrosLang.next_step.
      rewrite Hinst. unfold NatLang.next_step. rewrite E. simpl.
      split.
      * replace (pc + 1) with (S pc) by lia.
        rewrite (translated_position_next im dm fi fd max_char p pc _ E).
        simpl. lia.
      * intro x. unfold StringMacrosLang.call_macro, StringLang.update,
          NatLang.incr, NatLang.update.
        destruct (eqb_var v x) eqn:Hx.
        -- simpl. rewrite Hstate.
           replace (st_nat v + 1) with (S (st_nat v)) by lia.
           apply Hinc.
        -- apply Hstate.
    + destruct (translated_instruction_at im dm fi fd max_char p pc
        (NatLang.Instr lbl (NatLang.DECR v)) E) as [suffix Htranslate].
      assert (Hinst : nth_error (translate im dm fi fd max_char p) pc_str =
        Some (StringMacrosLang.Instr lbl
          (StringMacrosLang.MACRO dm fd (v :: nil) v))).
      { rewrite Htranslate, Hpos. unfold translated_position.
        rewrite nth_error_app2 by lia.
        replace (length (translate im dm fi fd max_char (firstn pc p)) -
          length (translate im dm fi fd max_char (firstn pc p))) with 0 by lia.
        reflexivity. }
      exists 1. simpl. unfold StringMacrosLang.next_step.
      rewrite Hinst. unfold NatLang.next_step. rewrite E. simpl.
      split.
      * replace (pc + 1) with (S pc) by lia.
        rewrite (translated_position_next im dm fi fd max_char p pc _ E).
        simpl. lia.
      * intro x. unfold StringMacrosLang.call_macro, StringLang.update,
          NatLang.decr, NatLang.update.
        destruct (eqb_var v x) eqn:Hx.
        -- simpl. rewrite Hstate. apply Hdec.
        -- apply Hstate.
    + eapply translated_if_step; eauto. split; assumption.
  - exists 0. simpl. unfold NatLang.next_step. rewrite E.
    split; assumption.
Qed.

Theorem nat_implies_string_macros : forall
    (incr_macro decr_macro : macro)
    (incr_function decr_function : list StringLang.string -> StringLang.string)
    (p : NatLang.program) initial max_char steps,
  implements incr_macro 0 1 0 incr_function ->
  implements decr_macro 0 1 0 decr_function ->
  (forall n, incr_function [nat_to_string n max_char] =
    nat_to_string (S n) max_char) ->
  (forall n, decr_function [nat_to_string n max_char] =
    nat_to_string (n - 1) max_char) ->
  exists str_steps,
    related incr_macro decr_macro incr_function decr_function p max_char
      (NatLang.compute_program p (NatLang.SNAP 0 initial) steps)
      (StringMacrosLang.compute_program
        (translate incr_macro decr_macro incr_function decr_function max_char p)
        (StringLang.SNAP 0
          (fun v => nat_to_string (initial v) max_char)) str_steps).
Proof.
  intros im dm fi fd p initial max_char steps Him Hdm Hinc Hdec.
  induction steps as [|steps IH].
  - exists 0. simpl. split; [reflexivity|reflexivity].
  - destruct IH as [n Hn].
    destruct (translated_step im dm fi fd p max_char
      (NatLang.compute_program p (NatLang.SNAP 0 initial) steps)
      (StringMacrosLang.compute_program
        (translate im dm fi fd max_char p)
        (StringLang.SNAP 0
          (fun v => nat_to_string (initial v) max_char)) n)
      Him Hdm Hinc Hdec Hn) as [m Hm].
    exists (n + m). simpl. rewrite compute_program_add. exact Hm.
Qed.

*)
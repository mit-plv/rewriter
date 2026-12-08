From Coq Require Import List.
From Coq Require Import Morphisms.
From Coq Require Import SetoidList.
Require Import Rewriter.Language.Language.
Require Import Rewriter.Language.Inversion.
Require Import Rewriter.Language.Wf.
Require Import Rewriter.Language.UnderLets.
Require Import Rewriter.Util.Prod.
Require Import Rewriter.Util.Sigma.
Require Import Rewriter.Util.Option.
Require Import Rewriter.Util.ListUtil.Forall.
Require Import Rewriter.Util.Tactics.BreakMatch.
Require Import Rewriter.Util.Tactics.DestructHead.
Require Import Rewriter.Util.Tactics.SpecializeAllWays.
Require Import Rewriter.Util.Tactics.SpecializeBy.
Require Import Rewriter.Util.Tactics.SplitInContext.
Require Import Rewriter.Util.Tactics.SetoidSubst.
Import Stdlib.Lists.List ListNotations. Local Open Scope list_scope.

Import EqNotations.
Module Compilers.
  Import Language.Compilers.
  Import Language.Inversion.Compilers.
  Import Language.Wf.Compilers.
  Import UnderLets.Compilers.
  Import ident.Notations.
  Import expr.Notations.
  Import invert_expr.

  Module SubstVarLike.
    Section with_ident.
      Context {base_type : Type}.
      Local Notation type := (type.type base_type).
      Context {ident : type -> Type}.
      Local Notation expr := (@expr.expr base_type ident).
      Section with_var.
        Context {var1 var2 : type -> Type}.
        Local Notation expr1 := (@expr.expr base_type ident var1).
        Local Notation expr2 := (@expr.expr base_type ident var2).
        Section with_var_like.
          Context (is_var_like1 : forall t, @expr var1 t -> bool)
                  (is_var_like2 : forall t, @expr var2 t -> bool).
          Local Notation subst_var_like1 := (@SubstVarLike.subst_var_like base_type ident var1 is_var_like1).
          Local Notation subst_var_like2 := (@SubstVarLike.subst_var_like base_type ident var2 is_var_like2).
          Definition is_var_like_wfT := forall G t e1 e2, expr.wf G (t:=t) e1 e2 -> is_var_like1 t e1 = is_var_like2 t e2.
          Context (is_var_like_good : is_var_like_wfT).

          Lemma wf_subst_var_like G1 G2 t e1 e2
                (HG1G2 : forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> expr.wf G2 v1 v2)
            : expr.wf G1 (t:=t) e1 e2 -> expr.wf G2 (subst_var_like1 e1) (subst_var_like2 e2).
          Proof.
            cbv [is_var_like_wfT] in *.
            intro Hwf; generalize dependent G2; induction Hwf;
              cbn [SubstVarLike.subst_var_like];
              repeat first [ match goal with
                             | [ H : is_var_like1 _ ?x = _, H' : is_var_like2 _ ?y = _ |- _ ]
                               => assert (is_var_like1 _ x = is_var_like2 _ y) by eauto; congruence
                             end
                           | progress wf_safe_t
                           | progress break_innermost_match
                           | solve [ wf_t ] ].
          Qed.
        End with_var_like.

        Section with_ident_like.
          Context (ident_is_good : forall t, ident t -> bool).

          Lemma wfT_is_recursively_var_or_ident
            : is_var_like_wfT (fun t => SubstVarLike.is_recursively_var_or_ident ident_is_good)
                              (fun t => SubstVarLike.is_recursively_var_or_ident ident_is_good).
          Proof.
            intros G t e1 e2 Hwf; induction Hwf; cbn [SubstVarLike.is_recursively_var_or_ident];
              congruence.
          Qed.
        End with_ident_like.

        Lemma wfT_is_var
          : is_var_like_wfT (fun _ e => match invert_Var e with Some _ => true | None => false end)
                            (fun _ e => match invert_Var e with Some _ => true | None => false end).
        Proof. intros G t e1 e2 Hwf; destruct Hwf; cbn [invert_Var]; reflexivity. Qed.
      End with_var.

      Local Notation SubstVarLike := (@SubstVarLike.SubstVarLike base_type ident).
      Local Notation SubstVar := (@SubstVarLike.SubstVar base_type ident).
      Local Notation SubstVarOrIdent := (@SubstVarLike.SubstVarOrIdent base_type ident).

      Lemma Wf_SubstVarLike (is_var_like : forall var t, @expr var t -> bool)
            (is_var_like_good : forall var1 var2, is_var_like_wfT (is_var_like var1) (is_var_like var2))
            {t} (e : expr.Expr t)
        : expr.Wf e -> expr.Wf (SubstVarLike is_var_like e).
      Proof.
        intros Hwf var1 var2; eapply wf_subst_var_like; eauto with nocore; cbn [In]; tauto.
      Qed.

      Lemma Wf_SubstVar {t} (e : expr.Expr t)
        : expr.Wf e -> expr.Wf (SubstVar e).
      Proof.
        intros Hwf var1 var2; eapply wf_subst_var_like; eauto using wfT_is_var with nocore; cbn [In]; tauto.
      Qed.

      Lemma Wf_SubstVarOrIdent (should_subst_ident : forall t, ident t -> bool)
            {t} (e : expr.Expr t)
        : expr.Wf e -> expr.Wf (SubstVarOrIdent should_subst_ident e).
      Proof.
        intros Hwf var1 var2; eapply wf_subst_var_like; eauto using wfT_is_recursively_var_or_ident with nocore; cbn [In]; tauto.
      Qed.

      Section interp.
        Context {base_interp : base_type -> Type}
                {interp_ident : forall t, ident t -> type.interp base_interp t}
                {interp_ident_Proper : forall t, Proper (eq ==> type.eqv) (interp_ident t)}.
        Section with_is_var_like.
          Context (is_var_like : forall t, @expr (type.interp base_interp) t -> bool).

          Lemma interp_subst_var_like_gen G t (e1 e2 : expr t)
                (HG : forall t v1 v2, List.In (existT _ t (v1, v2)) G -> expr.interp interp_ident v1 == v2)
                (Hwf : expr.wf G e1 e2)
            : expr.interp interp_ident (SubstVarLike.subst_var_like is_var_like e1) == expr.interp interp_ident e2.
          Proof.
            induction Hwf; cbn [SubstVarLike.subst_var_like]; cbv [Proper respectful] in *;
              interp_safe_t; break_innermost_match; interp_safe_t.
          Qed.

          Lemma interp_subst_var_like_gen_nil t (e1 e2 : expr t)
                (Hwf : expr.wf nil e1 e2)
            : expr.interp interp_ident (SubstVarLike.subst_var_like is_var_like e1) == expr.interp interp_ident e2.
          Proof. apply interp_subst_var_like_gen with (G:=nil); cbn [In]; eauto with nocore; tauto. Qed.
        End with_is_var_like.

        Lemma Interp_SubstVarLike (is_var_like : forall var t, @expr var t -> bool)
              {t} (e : expr.Expr t) (Hwf : expr.Wf e)
          : expr.Interp interp_ident (SubstVarLike is_var_like e) == expr.Interp interp_ident e.
        Proof. apply interp_subst_var_like_gen_nil, Hwf. Qed.

        Lemma Interp_SubstVar {t} (e : expr.Expr t) (Hwf : expr.Wf e)
          : expr.Interp interp_ident (SubstVar e) == expr.Interp interp_ident e.
        Proof. apply interp_subst_var_like_gen_nil, Hwf. Qed.

        Lemma Interp_SubstVarOrIdent (should_subst_ident : forall t, ident t -> bool)
              {t} (e : expr.Expr t) (Hwf : expr.Wf e)
          : expr.Interp interp_ident (SubstVarOrIdent should_subst_ident e) == expr.Interp interp_ident e.
        Proof. apply interp_subst_var_like_gen_nil, Hwf. Qed.
      End interp.
    End with_ident.
  End SubstVarLike.

  #[global] Hint Resolve SubstVarLike.Wf_SubstVar SubstVarLike.Wf_SubstVarLike SubstVarLike.Wf_SubstVarOrIdent : wf.
  #[global] Hint Opaque SubstVarLike.SubstVar SubstVarLike.SubstVarLike SubstVarLike.SubstVarOrIdent : wf interp rewrite.
  #[global] Hint Rewrite @SubstVarLike.Interp_SubstVar @SubstVarLike.Interp_SubstVarLike @SubstVarLike.Interp_SubstVarOrIdent : interp.

  Module UnderLets.
    Import UnderLets.Compilers.UnderLets.
    Section with_ident.
      Context {base_type : Type}.
      Local Notation type := (type.type base_type).
      Context {ident : type -> Type}.
      Local Notation expr := (@expr.expr base_type ident).
      Local Notation UnderLets := (@UnderLets base_type ident).

      Section with_var.
        Context {var1 var2 : type -> Type}.

        Inductive wf {T1 T2} {P : list { t : type & var1 t * var2 t }%type -> T1 -> T2 -> Prop}
          : list { t : type & var1 t * var2 t }%type -> @UnderLets var1 T1 -> @UnderLets var2 T2 -> Prop :=
        | Wf_Base G e1 e2 : P G e1 e2 -> wf G (Base e1) (Base e2)
        | Wf_UnderLet G A x1 x2 f1 f2
          : expr.wf G x1 x2
            -> (forall v1 v2, wf (existT _ A (v1, v2) :: G) (f1 v1) (f2 v2))
            -> wf G (UnderLet x1 f1) (UnderLet x2 f2).
        Global Arguments wf {T1 T2} P _ _ _.

        Lemma wf_Proper_list_impl {T1 T2}
              (P1 P2 : list { t : type & var1 t * var2 t }%type -> T1 -> T2 -> Prop)
              G1 G2
              (HP : forall seg v1 v2, P1 (seg ++ G1) v1 v2 -> P2 (seg ++ G2) v1 v2)
              (HG1G2 : forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
              e1 e2
              (Hwf : @wf T1 T2 P1 G1 e1 e2)
          : @wf T1 T2 P2 G2 e1 e2.
        Proof.
          generalize dependent G2; induction Hwf; constructor;
            repeat first [ progress cbn in *
                         | progress intros
                         | solve [ eauto ]
                         | progress subst
                         | progress destruct_head'_or
                         | progress inversion_sigma
                         | progress inversion_prod
                         | match goal with H : _ |- _ => apply H; clear H end
                         | wf_unsafe_t_step
                         | eapply (HP nil)
                         | rewrite ListUtil.app_cons_app_app in * ].
        Qed.

        Lemma wf_Proper_list {T1 T2}
              {P : list { t : type & var1 t * var2 t }%type -> T1 -> T2 -> Prop}
              (HP : forall G1 G2,
                  (forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
                  -> forall v1 v2, P G1 v1 v2 -> P G2 v1 v2)
              G1 G2
              (HG1G2 : forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
              e1 e2
              (Hwf : @wf T1 T2 P G1 e1 e2)
          : @wf T1 T2 P G2 e1 e2.
        Proof.
          eapply wf_Proper_list_impl; [ intros | | eassumption ]; eauto.
          eapply HP; [ | eassumption ]; intros *.
          rewrite !in_app_iff; intuition eauto.
        Qed.

        Lemma wf_to_expr {t} (x : @UnderLets var1 (@expr var1 t)) (y : @UnderLets var2 (@expr var2 t))
              G
          : wf (fun G => expr.wf G) G x y -> expr.wf G (to_expr x) (to_expr y).
        Proof.
          intro Hwf; induction Hwf; cbn [to_expr]; [ assumption | constructor; auto ].
        Qed.

        Lemma wf_of_expr {t} (x : @expr var1 t) (y : @expr var2 t)
              G
          : expr.wf G x y -> wf (fun G => expr.wf G) G (of_expr x) (of_expr y).
        Proof.
          intro Hwf; induction Hwf; cbn [of_expr]; repeat constructor; auto.
        Qed.

        Lemma wf_splice {A1 B1 A2 B2}
              {P : list { t : type & var1 t * var2 t }%type -> A1 -> A2 -> Prop}
              {Q : list { t : type & var1 t * var2 t }%type -> B1 -> B2 -> Prop}
              G
              (x1 : @UnderLets var1 A1) (x2 : @UnderLets var2 A2) (Hx : @wf _ _ P G x1 x2)
              (e1 : A1 -> @UnderLets var1 B1) (e2 : A2 -> @UnderLets var2 B2)
              (He : forall G' a1 a2, (exists seg, G' = seg ++ G) -> P G' a1 a2 -> @wf _ _ Q G' (e1 a1) (e2 a2))
          : @wf _ _ Q G (splice x1 e1) (splice x2 e2).
        Proof.
          assert (forall A (P : list A -> Prop), P nil -> exists l, P l).
          { intros; now eapply (ex_intro _ nil). }
          induction Hx; cbn [splice]; [ | constructor ];
            eauto; intros.
          match goal with H : _ |- _ => eapply H end;
            intros; destruct_head'_ex; subst.
          rewrite ListUtil.app_cons_app_app in *.
          eauto.
        Qed.

        Lemma wf_splice_list {A1 B1 A2 B2}
              {P_parts : nat -> list { t : type & var1 t * var2 t }%type -> A1 -> A2 -> Prop}
              {P : list { t : type & var1 t * var2 t }%type -> list A1 -> list A2 -> Prop}
              {Q : list { t : type & var1 t * var2 t }%type -> B1 -> B2 -> Prop}
              G
              (x1 : list (@UnderLets var1 A1)) (x2 : list (@UnderLets var2 A2))
              (P_parts_Proper_list : forall n G1 G2 a1 a2,
                  (forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
                  -> P_parts n G1 a1 a2 -> P_parts n G2 a1 a2)
              (HP : forall G' l1 l2,
                  (exists seg, G' = seg ++ G) -> length l1 = length x1 -> length l2 = length x2
                  -> (forall n v1 v2, nth_error l1 n = Some v1 -> nth_error l2 n = Some v2 -> P_parts n G' v1 v2)
                  -> P G' l1 l2)
              (Hx_len : length x1 = length x2)
              (Hx : forall n v1 v2, nth_error x1 n = Some v1 -> nth_error x2 n = Some v2 ->@wf _ _ (P_parts n) G v1 v2)
              (e1 : list A1 -> @UnderLets var1 B1) (e2 : list A2 -> @UnderLets var2 B2)
              (He : forall G' a1 a2, (exists seg, G' = seg ++ G) -> P G' a1 a2 -> @wf _ _ Q G' (e1 a1) (e2 a2))
          : @wf _ _ Q G (splice_list x1 e1) (splice_list x2 e2).
        Proof.
          assert (forall A (P : list A -> Prop), P nil -> exists l, P l).
          { intros; now eapply (ex_intro _ nil). }
          generalize dependent P; generalize dependent P_parts; generalize dependent G; generalize dependent e1; generalize dependent e2; generalize dependent x2;
            induction x1 as [|x1 xs1 IHx1], x2 as [|x2 xs2];
            cbn [splice_list length nth_error]; intros; try congruence.
          { eapply He; [ exists nil; reflexivity | eapply HP; eauto ].
            intros []; cbn [nth_error]; intros; congruence. }
          { inversion Hx_len; clear Hx_len.
            pose proof (fun n => Hx (S n)) as Hxs.
            specialize (Hx O).
            cbn [nth_error] in *.
            eapply wf_splice; [ eapply Hx; reflexivity | wf_safe_t ].
            destruct_head'_ex; subst.
            lazymatch goal with
            | [ |- wf _ _ (splice_list _ (fun _ => ?e1 (?a1 :: _))) (splice_list _ (fun _ => ?e2 (?a2 :: _))) ]
              => eapply IHx1 with (P_parts:=fun n => P_parts (S n)) (P:=fun G' l1 l2 => P G' (a1::l1) (a2::l2))
            end; wf_safe_t; destruct_head'_ex; wf_safe_t.
            { eapply wf_Proper_list; [ | | eapply Hxs ]; wf_t. }
            { eapply HP; cbn [length]; rewrite ?app_assoc; eauto; [].
              intros []; cbn [nth_error]; wf_safe_t; inversion_option; wf_safe_t.
              { eapply P_parts_Proper_list; [ | eauto ]; wf_t. }
              { eapply P_parts_Proper_list; [ | eauto ]; wf_t. } }
            { eapply He; eauto; rewrite ?app_assoc; eauto. } }
        Qed.

        Lemma wf_splice_list_no_order_nth_error {A1 B1 A2 B2}
              {P : list { t : type & var1 t * var2 t }%type -> A1 -> A2 -> Prop}
              {Q : list { t : type & var1 t * var2 t }%type -> B1 -> B2 -> Prop}
              G
              (x1 : list (@UnderLets var1 A1)) (x2 : list (@UnderLets var2 A2))
              (P_Proper_list : forall G1 G2 a1 a2,
                  (forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
                  -> P G1 a1 a2 -> P G2 a1 a2)
              (Hx_len : length x1 = length x2)
              (Hx : forall n v1 v2, nth_error x1 n = Some v1 -> nth_error x2 n = Some v2 ->@wf _ _ P G v1 v2)
              (e1 : list A1 -> @UnderLets var1 B1) (e2 : list A2 -> @UnderLets var2 B2)
              (He : forall G' a1 a2, (exists seg, G' = seg ++ G)
                                     -> length a1 = length x1
                                     -> length a2 = length x2
                                     -> (forall v1 v2, List.In (v1, v2) (combine a1 a2) -> P G' v1 v2)
                                     -> @wf _ _ Q G' (e1 a1) (e2 a2))
          : @wf _ _ Q G (splice_list x1 e1) (splice_list x2 e2).
        Proof.
          apply @wf_splice_list
            with (P_parts := fun _ => P)
                 (P:=fun G' l1 l2 => length l1 = length x1 /\ length l2 = length x2
                                     /\ forall v1 v2, List.In (v1, v2) (combine l1 l2) -> P G' v1 v2);
            repeat first [ progress wf_safe_t
                         | apply conj
                         | progress inversion_option
                         | progress destruct_head'_ex
                         | progress break_innermost_match_hyps
                         | match goal with
                           | [ H : In _ (combine _ _) |- _ ] => apply ListUtil.In_nth_error_value in H
                           | [ H : context[nth_error (combine _ _) _] |- _ ]
                             => rewrite ListUtil.nth_error_combine in H
                           end ].
        Qed.

        Lemma wf_splice_list_no_order {A1 B1 A2 B2}
              {P : list { t : type & var1 t * var2 t }%type -> A1 -> A2 -> Prop}
              {Q : list { t : type & var1 t * var2 t }%type -> B1 -> B2 -> Prop}
              G
              (x1 : list (@UnderLets var1 A1)) (x2 : list (@UnderLets var2 A2))
              (P_Proper_list : forall G1 G2 a1 a2,
                  (forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
                  -> P G1 a1 a2 -> P G2 a1 a2)
              (Hx : List.Forall2 (wf P G) x1 x2)
              (e1 : list A1 -> @UnderLets var1 B1) (e2 : list A2 -> @UnderLets var2 B2)
              (He : forall G' a1 a2, (exists seg, G' = seg ++ G)
                                     -> length a1 = length x1
                                     -> length a2 = length x2
                                     -> List.Forall2 (P G') a1 a2
                                     -> @wf _ _ Q G' (e1 a1) (e2 a2))
          : @wf _ _ Q G (splice_list x1 e1) (splice_list x2 e2).
        Proof.
          setoid_rewrite Forall2_forall_In_combine_iff in He.
          apply @wf_splice_list_no_order_nth_error with (P:=P); try assumption;
            eauto using eq_length_Forall2.
          { intro n; rewrite Forall2_forall_iff_nth_error in Hx; specialize (Hx n).
            intros; cbv [option_eq] in *; break_innermost_match_hyps; inversion_option; subst; assumption. }
          { rewrite Forall2_forall_In_combine_iff in Hx; destruct Hx.
            intros; eapply He; try apply conj; eauto; congruence. }
        Qed.

        Lemma wf_list_rect {A B Pnil Pcons ls A' B' Pnil' Pcons' ls'} {RA : A -> A' -> Prop} {RB G}
              (Hnil : wf RB G Pnil Pnil')
              (Hcons : forall x x',
                  RA x x'
                  -> forall l l',
                    List.Forall2 RA l l'
                    -> forall rec rec',
                      wf RB G rec rec'
                      -> wf RB G (Pcons x l rec) (Pcons' x' l' rec'))
              (Hls : List.Forall2 RA ls ls')
          : wf RB G
               (list_rect
                  (fun _ : list _ => @UnderLets var1 B)
                  Pnil
                  Pcons
                  ls)
               (list_rect
                  (fun _ : list _ => @UnderLets var2 B')
                  Pnil'
                  Pcons'
                  ls').
        Proof using Type. induction Hls; cbn [list_rect] in *; auto. Qed.

        Lemma wf_list_rect_arrow {T A B PN PC l v T' A' B' PN' PC' l' v' R}
              {RT : T -> T' -> Prop}
              {R' : _ -> A -> A' -> Prop} {G seg G'}
              (Hnil : forall seg G' x x',
                  G' = seg ++ G
                  -> R' seg x x'
                  -> wf R G' (PN x) (PN' x'))
              (Hcons : forall seg G' x x' xs xs' rec rec',
                  G' = seg ++ G
                  -> RT x x'
                  -> List.Forall2 RT xs xs'
                  -> (forall seg' G'' v v',
                         G'' = seg' ++ G'
                         -> R' seg' v v'
                         -> wf R G'' (rec v) (rec' v'))
                  -> forall v v',
                      R' seg v v'
                      -> wf R G' (PC x xs rec v) (PC' x' xs' rec' v'))
              (HR : forall G1 G2,
                  (forall t v1 v2, In (existT _ t (v1, v2)) G1 -> In (existT _ t (v1, v2)) G2)
                  -> forall v1 v2, R G1 v1 v2 -> R G2 v1 v2)
              (Hl : List.Forall2 RT l l')
              (HG : G' = seg ++ G)
              (Hx : R' seg v v')
          : wf
              R G'
              (list_rect (fun _ : list T => A -> @UnderLets var1 B) PN PC l v)
              (list_rect (fun _ : list T' => A' -> @UnderLets var2 B') PN' PC' l' v').
        Proof using Type.
          revert seg G' HG v v' Hx.
          induction Hl as [|x x' xs xs' Hx Hxs IHxs]; cbn [list_rect] in *; eauto.
          intros; subst; eapply Hcons; try eassumption; eauto.
          intros; subst; eapply wf_Proper_list; revgoals; try assumption.
          { eapply IHxs; try eassumption; reflexivity. }
          { wf_t. }
        Qed.

        Lemma wf_nat_rect {A PO PS n A' PO' PS' n' R G}
              (Hnil : wf R G PO PO')
              (Hcons : forall n rec rec',
                  wf R G rec rec'
                  -> wf R G (PS n rec) (PS' n rec'))
              (Hn : n = n')
          : wf R G
               (nat_rect (fun _ => @UnderLets var1 A) PO PS n)
               (nat_rect (fun _ => @UnderLets var2 A') PO' PS' n').
        Proof using Type. subst n'; induction n; cbn [nat_rect] in *; auto. Qed.

        Lemma wf_nat_rect_arrow {A B PO PS n x A' B' PO' PS' n' x' R}
              {R' : _ -> A -> A' -> Prop} {G seg G'}
              (Hnil : forall seg G' x x',
                  G' = seg ++ G
                  -> R' seg x x'
                  -> wf R G' (PO x) (PO' x'))
              (Hcons : forall seg G' n rec rec',
                  G' = seg ++ G
                  -> (forall seg' G'' x x',
                         G'' = seg' ++ G'
                         -> R' seg' x x'
                         -> wf R G'' (rec x) (rec' x'))
                  -> forall x x',
                      R' seg x x'
                      -> wf R G' (PS n rec x) (PS' n rec' x'))
              (HR : forall G1 G2,
                  (forall t v1 v2, In (existT _ t (v1, v2)) G1 -> In (existT _ t (v1, v2)) G2)
                  -> forall v1 v2, R G1 v1 v2 -> R G2 v1 v2)
              (Hn : n = n')
              (HG : G' = seg ++ G)
              (Hx : R' seg x x')
          : wf R G'
               (nat_rect (fun _ => A -> @UnderLets var1 B) PO PS n x)
               (nat_rect (fun _ => A' -> @UnderLets var2 B') PO' PS' n' x').
        Proof using Type.
          subst n'; revert seg G' HG x x' Hx.
          induction n as [|n IHn]; cbn [nat_rect] in *; eauto.
          intros; subst; eapply Hcons; try eassumption; eauto.
          intros; subst; eapply wf_Proper_list; revgoals; try assumption.
          { eapply IHn; try eassumption; reflexivity. }
          { wf_t. }
        Qed.
      End with_var.

      Section with_var2.
        Context {var1 var2 var1' var2' : type -> Type}.

        Lemma wf_flat_map {T1 T2 e1 e2 f1 f2 f'1 f'2 G G'}
              (R : forall t, list _ -> var1' t -> var2' t -> Prop)
              (P : list _ -> T1 -> T2 -> Prop)
              (HR : forall G1 G2,
                  (forall t v1 v2, List.In (existT _ t (v1, v2)) G1 -> List.In (existT _ t (v1, v2)) G2)
                  -> forall t e1 e2, R t G1 e1 e2 -> R t G2 e1 e2)
              (Hwf : wf P G' e1 e2)
              (Hf : forall G G',
                  (forall t v1 v2,
                      In (existT _ t (v1, v2)) G' -> R t G v1 v2)
                  -> forall t e1 e2,
                    expr.wf G' e1 e2
                    -> wf (fun G' => expr.wf G') G (f1 t e1) (f2 t e2))
              (Hf' : forall t' G' (v1 : var1 t') (v2 : var2 t'),
                  R t' (existT _ t' (v1, v2) :: G') (f'1 t' v1) (f'2 t' v2))
              (HG : forall t' v1' v2',
                  In (existT _ t' (v1', v2')) G'
                  -> R t' G v1' v2')
          : wf
              (fun G e1 e2
               => exists G',
                   (forall t v1 v2, List.In (existT _ t (v1, v2)) G' -> R t G v1 v2)
                   /\ P G' e1 e2)
              G
              (@UnderLets.flat_map _ ident var1' ident var1 f1 f'1 T1 e1)
              (@UnderLets.flat_map _ ident var2' ident var2 f2 f'2 T2 e2).
        Proof using Type.
          generalize dependent G; induction Hwf; cbn [UnderLets.flat_map]; intros.
          { constructor; hnf; eauto. }
          { eapply @wf_splice; [ eapply Hf; eassumption | ].
            intros; constructor; auto; intros.
            match goal with H : _ |- _ => eapply H end.
            cbn [List.In]; intros; destruct_head'_or; inversion_sigma; inversion_prod; subst; cbn [eq_rect fst snd] in *.
            { apply Hf'. }
            { destruct_head'_ex; subst.
              eapply HR; revgoals; [ eapply HG | ]; wf_t. } }
        Qed.
      End with_var2.

      Section for_interp2.
        Context {base_interp : base_type -> Type}
                (ident_interp : forall t, ident t -> type.interp base_interp t)
                {var : type -> Type}.

        Fixpoint interp_related_gen {T1 t} (R' : forall t, var t -> type.interp base_interp t -> Prop) (R : T1 -> type.interp base_interp t -> Prop) (e : @UnderLets var T1) (v2 : type.interp base_interp t) : Prop
          := match e with
             | Base v1 => R v1 v2
             | UnderLet t e f (* combine the App rule with the Abs rule *)
               => exists fv ev,
                  expr.interp_related_gen ident_interp R' e ev
                  /\ (forall x1 x2,
                         R' _ x1 x2
                         -> @interp_related_gen T1 _ R' R (f x1) (fv x2))
                  /\ fv ev == v2
             end.

        Lemma to_expr_interp_related_gen_iff (R : forall t, var t -> type.interp base_interp t -> Prop) {t e v}
          : interp_related_gen R (expr.interp_related_gen ident_interp R (t:=t)) e v
            <-> expr.interp_related_gen ident_interp R (UnderLets.to_expr e) v.
        Proof using Type.
          revert v; induction e; cbn [UnderLets.to_expr interp_related_gen expr.interp_related_gen]; try reflexivity.
          setoid_rewrite H.
          reflexivity.
        Qed.

        Lemma of_expr_interp_related_gen_iff (R : forall t, var t -> type.interp base_interp t -> Prop) {t e v}
          : interp_related_gen R (expr.interp_related_gen ident_interp R (t:=t)) (UnderLets.of_expr e) v
            <-> expr.interp_related_gen ident_interp R e v.
        Proof using Type.
          revert v; induction e; cbn [UnderLets.of_expr interp_related_gen expr.interp_related_gen]; try reflexivity.
          setoid_rewrite H.
          reflexivity.
        Qed.

        Global Instance interp_related_gen_Proper_impl {T1 T2 R}
          : Proper (pointwise_relation _ (pointwise_relation _ Basics.impl) ==> eq ==> eq ==> Basics.impl) (@interp_related_gen T1 T2 R) | 20.
        Proof using Type.
          cbv [pointwise_relation respectful Proper].
          intros R1 R2 HR x y ? x' y' H'; subst y y'.
          revert x'; induction x; [ apply HR | ]; cbn [interp_related_gen].
          setoid_rewrite H; reflexivity.
        Qed.

        Global Instance interp_related_gen_Proper_iff {T1 T2 R}
          : Proper (pointwise_relation _ (pointwise_relation _ iff) ==> eq ==> eq ==> iff) (@interp_related_gen T1 T2 R) | 10.
        Proof using Type.
          cbv [pointwise_relation respectful Proper].
          intros R1 R2 HR x y ? x' y' H'; subst y y'.
          revert x'; induction x; [ apply HR | ]; cbn [interp_related_gen].
          setoid_rewrite H; reflexivity.
        Qed.

        Lemma eqv_of_interp_related_gen {T1 t R' R e v1 v2}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : @interp_related_gen T1 t R' R e v1
            -> @interp_related_gen T1 t R' R e v2
            -> v1 == v2.
        Proof using Type.
          generalize dependent t; induction e; cbn [interp_related_gen];
            repeat first [ progress intros
                         | progress destruct_head'_ex
                         | progress destruct_head'_and
                         | solve [ eauto ]
                         | match goal with
                           | [ H : _ == ?x |- _ ] => is_var x; setoid_subst x
                           | [ H : expr.interp_related_gen _ _ _ ?x, H' : expr.interp_related_gen _ _ _ ?y |- _ ?x == _ ?y ]
                             => let H'' := fresh in
                                pose proof (expr.eqv_of_interp_related_gen HR'_iff H H') as H'';
                                rewrite <- HR'_iff in H'';
                                destruct H''; clear H H' HR'_iff
                           | [ H : _ |- _ ] => eapply H; clear H
                           end ].
        Qed.

        Lemma eqv_iff_interp_related_gen {T1 t R' R}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : forall v1 v2,
            (exists e, @interp_related_gen T1 t R' R e v1
                       /\ @interp_related_gen T1 t R' R e v2)
            <-> @type.eqv t v1 v2.
        Proof using Type.
          intros v1 v2; split; [ intros [? [? ?] ] | intros ].
          { eapply eqv_of_interp_related_gen; eassumption. }
          { destruct (proj2 (HR_iff v1 v2) ltac:(eassumption)) as [v ?];
              exists (UnderLets.Base v); cbn; assumption. }
        Qed.

        Lemma eqv_iff_interp_related_gen1 {T1 t R' R}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : forall v,
            (exists e, @interp_related_gen T1 t R' R e v)
            <-> @type.eqv t v v.
        Proof using Type.
          intros; erewrite <- eqv_iff_interp_related_gen by eassumption.
          split; intros; destruct_head'_ex; destruct_head'_and; eauto.
        Qed.

        Global Instance interp_related_gen_Proper_eqv_impl {T1 t R' R}
              {R_Proper : Proper (eq ==> type.eqv ==> Basics.impl) R}
          : Proper (eq ==> type.eqv ==> Basics.impl) (@interp_related_gen T1 t R' R) | 20.
        Proof using Type.
          intros e e' ? x y H H'; subst e'.
          induction e; cbn [interp_related_gen] in *.
          all: repeat first [ progress destruct_head'_ex
                            | progress destruct_head'_and
                            | eapply R_Proper; try eassumption; reflexivity
                            | etransitivity; (idtac + symmetry); eassumption
                            | (do 2 eexists; repeat apply conj; [ eassumption | eassumption | ]) ].
        Qed.

        Local Hint Extern 5 => symmetry : sym.
        Global Instance interp_related_gen_Proper_eqv_flip_impl {T1 t R' R}
               {R_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) R}
          : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) (@interp_related_gen T1 t R' R) | 30.
        Proof using Type.
          repeat intro; subst; eapply @interp_related_gen_Proper_eqv_impl;
            cbv [Proper respectful Basics.flip Basics.impl] in *;
            intros; subst; eauto with core sym.
        Qed.

        Global Instance interp_related_gen_Proper_eqv_iff {T1 t R' R}
              {R_Proper : Proper (eq ==> type.eqv ==> iff) R}
          : Proper (eq ==> type.eqv ==> iff) (@interp_related_gen T1 t R' R) | 10.
        Proof using Type.
          repeat intro; subst; split; eapply @interp_related_gen_Proper_eqv_impl;
            cbv [Proper respectful Basics.flip Basics.impl] in *;
            split_iff; try split;
              intros; subst; eauto with core sym.
        Qed.

        Local Hint Resolve expr.eqv_iff_ex_eqv2 : core.

        Lemma splice_interp_related_gen_iff {A B T R' R x e} {v : type.interp _ T}
          : interp_related_gen R' R (@UnderLets.splice _ ident _ A B x e) v
            <-> interp_related_gen
                  R'
                  (fun xv => interp_related_gen R' R (e xv))
                  x v.
        Proof using Type.
          revert v; induction x; cbn [UnderLets.splice interp_related_gen]; [ reflexivity | ].
          match goal with H : _ |- _ => setoid_rewrite H end.
          reflexivity.
        Qed.

        Lemma splice_list_interp_related_gen_iff_gen {A B T R' R x e1 e2 base} {v : type.interp _ T}
              (He1e2 : forall ls', e1 ls' = e2 (base ++ ls'))
          : interp_related_gen R' R (@UnderLets.splice_list _ ident _ A B x e1) v
            <-> list_rect
                  (fun _ => list _ -> _ -> Prop)
                  (fun ls v => interp_related_gen R' R (e2 ls) v)
                  (fun x xs recP ls v
                   => interp_related_gen
                        R'
                        (fun x' v => recP (ls ++ [x']) v)
                        x
                        v)
                  x
                  base
                  v.
        Proof using Type.
          revert base v e1 e2 He1e2; induction x as [|? ? IHx]; cbn [UnderLets.splice_list interp_related_gen list_rect]; intros.
          { intros; rewrite He1e2, ?app_nil_r; reflexivity. }
          { setoid_rewrite splice_interp_related_gen_iff.
            apply interp_related_gen_Proper_iff; [ | reflexivity.. ]; cbv [pointwise_relation]; intros.
            specialize (fun v => IHx (base ++ [v])).
            setoid_rewrite IHx; [ reflexivity | ].
            intros; rewrite He1e2, <- ?app_assoc; reflexivity. }
        Qed.

        Lemma splice_list_interp_related_gen_iff {A B T R' R x e} {v : type.interp _ T}
          : interp_related_gen R' R (@UnderLets.splice_list _ ident _ A B x e) v
            <-> list_rect
                  (fun _ => list _ -> _ -> Prop)
                  (fun ls v => interp_related_gen R' R (e ls) v)
                  (fun x xs recP ls v
                   => interp_related_gen
                        R'
                        (fun x' v => recP (ls ++ [x']) v)
                        x
                        v)
                  x
                  nil
                  v.
        Proof using Type.
          apply splice_list_interp_related_gen_iff_gen; reflexivity.
        Qed.

        Lemma splice_interp_related_gen_of_ex {A B T T' R' RA RB x e} {v : type.interp _ T}
              {RB_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) RB}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HRA_iff : forall v1 v2, (exists v, RA v v1 /\ RA v v2) <-> v1 == v2)
              (HRB_iff : forall v1 v2, (exists v, RB v v1 /\ RB v v2) <-> v1 == v2)
          : (exists ev (xv : type.interp _ T'),
                interp_related_gen R' RA x xv
                /\ (forall x1 x2,
                       RA x1 x2
                       -> interp_related_gen R' RB (e x1) (ev x2))
                /\ ev xv == v)
            -> interp_related_gen R' RB (@UnderLets.splice _ ident _ A B x e) v.
        Proof using Type.
          unique pose proof (fun e v1 v2 => eqv_of_interp_related_gen HR'_iff HRA_iff (e:=e) (v1:=v1) (v2:=v2)).
          revert e v; induction x; cbn [interp_related_gen UnderLets.splice]; intros.
          all: repeat first [ progress destruct_head'_ex
                            | progress destruct_head'_and
                            | progress subst
                            | reflexivity
                            | match goal with
                              | [ H : _ == ?x |- _ ] => is_var x; setoid_subst x
                              | [ H : _ |- _ ] => tryif first [ constr_eq H HRA_iff | constr_eq H HR'_iff | constr_eq H HRB_iff ] then fail else (apply H; clear H)
                              | [ Hv : ?f ?x == ?v, Hx : ?f' ?x' == ?x |- exists fv xv, _ /\ _ /\ fv xv == ?v ]
                                => exists (fun x'' => f (f' x'')), x'; repeat apply conj
                              | [ |- exists fv xv, _ /\ _ /\ fv xv == ?f ?x ]
                                => exists f, x; repeat apply conj
                              end
                            | progress intros ].
          all: repeat first [ (idtac + symmetry); assumption
                            | match goal with
                              | [ H : ?R _ ?x, H' : forall a b, ?R a b -> interp_related_gen _ _ _ (?g _) |- ?f (?g ?x) == ?f (?g ?x) ]
                                => specialize (H' _ _ H); eapply eqv_of_interp_related_gen in H'; try eassumption
                              | [ HR : forall v1 v2, (exists v, ?R v v1 /\ ?R v v2) <-> v1 == v2,
                                    H : ?x == ?y,
                                    H' : forall a b, ?R a b -> interp_related_gen _ _ _ (?f b) |- ?f ?x == ?f ?y ]
                                => let H1 := fresh in
                                   let H2 := fresh in
                                   rewrite <- HR in H;
                                   destruct H as [? [H1 H2] ];
                                   let H1' := fresh in
                                   let H2' := fresh in
                                   pose proof (H' _ _ H1) as H1';
                                   pose proof (H' _ _ H2) as H2';
                                   eapply eqv_of_interp_related_gen in H1'; [ | eassumption .. ];
                                   eapply eqv_of_interp_related_gen in H2'; [ | eassumption .. ]
                              end ].
        Qed.

        Lemma eqv_iff_ex_eqv2_Forall {T t} {R : T -> type.interp base_interp t -> Prop}
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : forall v1 v2,
            (exists v, Forall2 R v v1 /\ Forall2 R v v2) <-> Forall2 type.eqv v1 v2.
        Proof using Type.
          clear -HR_iff.
          split_iff.
          induction v1 as [|v vs IH], v2 as [|v' vs'];
            split; intro; split_iff.
          all: repeat first [ constructor
                            | progress destruct_head'_ex
                            | progress destruct_head'_and
                            | progress subst
                            | match goal with
                              | [ H : Forall2 _ ?x ?y |- _ ]
                                => first [ match x with cons _ _ => idtac | nil => idtac end
                                         | match y with cons _ _ => idtac | nil => idtac end ];
                                   inversion H; clear H
                              end
                            | solve [ eauto
                                    | specialize_all_ways; destruct_head'_ex; destruct_head'_and; eauto ] ].
        Qed.

        Lemma splice_list_interp_related_gen_of_ex {A B T T' R' RA RB x e} {v : type.interp _ T}
              {RB_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) RB}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HRA_iff : forall v1 v2, (exists v, RA v v1 /\ RA v v2) <-> v1 == v2)
              (HRB_iff : forall v1 v2, (exists v, RB v v1 /\ RB v v2) <-> v1 == v2)
          : (exists ev (xv : list (type.interp _ T')),
                    List.Forall2 (interp_related_gen R' RA) x xv
                    /\ (forall x1 x2,
                           List.length x2 = List.length xv
                           -> List.Forall2 RA x1 x2
                           -> interp_related_gen R' RB (e x1) (ev x2))
                    /\ ev xv == v)
            -> interp_related_gen R' RB (@UnderLets.splice_list _ ident _ A B x e) v.
        Proof using Type.
          revert e v; induction x as [|x xs IHxs]; cbn [interp_related_gen UnderLets.splice_list]; intros.
          all: repeat first [ progress destruct_head'_ex
                            | progress destruct_head'_and
                            | progress cbn [List.length] in *
                            | progress subst
                            | reflexivity
                            | match goal with
                              | [ H : List.Forall2 _ nil ?x |- _ ] => is_var x; inversion H; clear H
                              | [ H : List.Forall2 _ (cons _ _) ?x |- _ ] => is_var x; inversion H; clear H
                              | [ |- List.Forall2 _ _ _ ] => constructor
                              | [ H : _ == ?x |- _ ] => is_var x; setoid_subst x
                              | [ H : _ |- _ ] => apply H; clear H
                              end ].
          lazymatch goal with
          | [ H : forall l1 l2, length l2 = S (length _) -> Forall2 _ l1 l2 -> _ |- _ ]
            => specialize (fun l ls l' ls' (pf0 : length _ = _) pf1 pf2 => H (cons l ls) (cons l' ls') (f_equal S pf0) (Forall2_cons _ _ pf1 pf2))
          end.
          eapply splice_interp_related_gen_of_ex; try eassumption; [].
          match goal with
          | [ H : ?R ?x ?y |- exists fv xv, ?R ?x xv /\ _ /\ fv xv == ?v ]
            => let f := lazymatch (eval pattern y in v) with ?f _ => f end in
               exists f, y
          end.
          repeat apply conj; intros; try assumption.
          { eapply IHxs.
            match goal with
            | [ H : ?R ?x ?y |- exists fv xv, ?R ?x xv /\ _ /\ fv xv == ?v ]
              => let f := lazymatch (eval pattern y in v) with ?f _ => f end in
                 exists f, y
            end.
            repeat apply conj; intros; try assumption.
            { match goal with H : _ |- _ => eapply H; clear H end; eassumption. }
            { repeat match goal with
                     | [ H : context G[interp_related_gen ?R1 ?R2] |- _ ]
                       => let rep := open_constr:(fun _ v => v == v) in
                          let G' := context G[rep] in
                          let G' := (eval cbv beta in G') in
                          unique assert G';
                            [ intros;
                              first [ eapply eqv_of_interp_related_gen; [ eassumption | eassumption | eapply H | eapply H ]; eassumption
                                    | eapply Forall2_Proper_impl; [ .. | eapply H ]; clear H; try reflexivity; repeat intro; eapply eqv_of_interp_related_gen; [ eassumption | eassumption | | ]; try eassumption ]
                            | ]
                     | [ H : Forall2 (fun _ => ?P) ?x ?y |- _ ]
                       => unique assert (Forall P y) by now rewrite Forall2_Forall_iff_ignore_r in H
                     end.
              repeat first [ progress destruct_head'_ex
                           | progress destruct_head'_and
                           | solve [ eauto ]
                           | match goal with
                             | [ H : Forall (fun x => x == x) _ |- _ ]
                               => erewrite <- (Forall2_Forall (R:=type.eqv)), <- eqv_iff_ex_eqv2_Forall in H by eassumption
                             end ]. } }
          { repeat match goal with
                   | [ H : context G[interp_related_gen ?R1 ?R2] |- _ ]
                     => let rep := open_constr:(fun _ v => v == v) in
                        let G' := context G[rep] in
                        let G' := (eval cbv beta in G') in
                        unique assert G';
                          [ intros;
                            first [ eapply eqv_of_interp_related_gen; [ eassumption | eassumption | eapply H | eapply H ]; eassumption
                                  | eapply Forall2_Proper_impl; [ .. | eapply H ]; clear H; try reflexivity; repeat intro; eapply eqv_of_interp_related_gen; [ eassumption | eassumption | | ]; try eassumption ]
                          | ]
                   | [ H : Forall2 (fun _ => ?P) ?x ?y |- _ ]
                     => unique assert (Forall P y) by now rewrite Forall2_Forall_iff_ignore_r in H
                   | [ HR : forall x y, ex (@?P x y) <-> x == y, H' : ?a == ?b |- _ ]
                     => let T := (eval cbv beta in (ex (P a b))) in
                        unique assert T by now rewrite <- HR in H'
                   end.
            repeat first [ progress destruct_head'_ex
                         | progress destruct_head'_and
                         | solve [ eauto ]
                         | match goal with
                           | [ H : Forall (fun x => x == x) _ |- _ ]
                             => erewrite <- (Forall2_Forall (R:=type.eqv)), <- eqv_iff_ex_eqv2_Forall in H by eassumption
                           end ]. }
        Qed.

        Lemma list_rect_interp_related_gen {A B Pnil Pcons ls B' Pnil' Pcons' ls' R' R}
              (Hnil : interp_related_gen R' R Pnil Pnil')
              (Hcons : forall x x',
                  expr.interp_related_gen ident_interp R' x x'
                  -> forall l l',
                    List.Forall2 (expr.interp_related_gen ident_interp R') l l'
                    -> forall rec rec',
                      interp_related_gen R' R rec rec'
                      -> interp_related_gen R' R (Pcons x l rec) (Pcons' x' l' rec'))
              (Hls : List.Forall2 (expr.interp_related_gen ident_interp R' (t:=A)) ls ls')
          : interp_related_gen
              R' R
              (list_rect
                 (fun _ : list _ => UnderLets _ B)
                 Pnil
                 Pcons
                 ls)
              (list_rect
                 (fun _ : list _ => type.interp _ B')
                 Pnil'
                 Pcons'
                 ls').
        Proof using Type. induction Hls; cbn [list_rect] in *; auto. Qed.

        Lemma list_rect_arrow_interp_related_gen {A B C Pnil Pcons ls x B' C' Pnil' Pcons' ls' x' R'' R}
              {R' : B -> B' -> Prop}
              (Hnil : forall x x', R' x x' -> interp_related_gen R'' R (Pnil x) (Pnil' x'))
              (Hcons : forall x x',
                  expr.interp_related_gen ident_interp R'' x x'
                  -> forall l l',
                    List.Forall2 (expr.interp_related_gen ident_interp R'') l l'
                    -> forall rec rec',
                      (forall v v', R' v v' -> interp_related_gen R'' R (rec v) (rec' v'))
                      -> forall v v',
                        R' v v'
                        -> interp_related_gen R'' R (Pcons x l rec v) (Pcons' x' l' rec' v'))
              (Hls : List.Forall2 (expr.interp_related_gen ident_interp R'' (t:=A)) ls ls')
              (Hx : R' x x')
          : interp_related_gen
              R'' R
              (list_rect
                 (fun _ : list _ => B -> UnderLets _ C)
                 Pnil
                 Pcons
                 ls
                 x)
              (list_rect
                 (fun _ : list _ => B' -> type.interp _ C')
                 Pnil'
                 Pcons'
                 ls'
                 x').
        Proof using Type. revert x x' Hx; induction Hls; cbn [list_rect] in *; auto. Qed.

        Lemma nat_rect_interp_related_gen {A PO PS n A' PO' PS' n' R' R}
              (Hnil : interp_related_gen R' R PO PO')
              (Hcons : forall n rec rec',
                  interp_related_gen R' R rec rec'
                  -> interp_related_gen R' R (PS n rec) (PS' n rec'))
              (Hn : n = n')
          : interp_related_gen
              R' R
              (nat_rect (fun _ => UnderLets _ A) PO PS n)
              (nat_rect (fun _ => type.interp _ A') PO' PS' n').
        Proof using Type. subst n'; induction n; cbn [nat_rect] in *; auto. Qed.

        Lemma nat_rect_arrow_interp_related_gen {A B PO PS n x A' B' PO' PS' n' x' R'' R}
              {R' : A -> A' -> Prop}
              (Hnil : forall x x', R' x x' -> interp_related_gen R'' R (PO x) (PO' x'))
              (Hcons : forall n rec rec',
                  (forall x x', R' x x' -> interp_related_gen R'' R (rec x) (rec' x'))
                  -> forall x x',
                    R' x x'
                    -> interp_related_gen R'' R (PS n rec x) (PS' n rec' x'))
              (Hn : n = n')
              (Hx : R' x x')
          : interp_related_gen
              R'' R
              (nat_rect (fun _ => A -> UnderLets _ B) PO PS n x)
              (nat_rect (fun _ => A' -> type.interp _ B') PO' PS' n' x').
        Proof using Type. subst n'; revert x x' Hx; induction n; cbn [nat_rect] in *; auto. Qed.

        Lemma interp_related_gen_Proper_impl_same_UnderLets {A B B' R' R1 R2 e v f}
              (HR1_iff : forall v1 v2, (exists v, R1 v v1 /\ R1 v v2) <-> v1 == v2)
              (HR2_iff : forall v1 v2, (exists v, R2 v v1 /\ R2 v v2) <-> v1 == v2)
              (HR : forall e v, (R1 e v : Prop) -> (R2 e (f v) : Prop))
          : @interp_related_gen A B R' R1 e v
            -> @interp_related_gen A B' R' R2 e (f v).
        Proof using Type.
          revert f v HR; induction e; cbn [interp_related_gen]; [ now eauto | ]; intros F v HR H'.
          destruct H' as [fv H']; exists (fun ev => F (fv ev)).
          repeat first [ let x := fresh "x" in destruct H' as [x H']; exists x
                       | let x := fresh "x" in intro x; specialize (H' x)
                       | let H := fresh "H" in destruct H' as [H H']; split; [ exact H || now eauto || now subst | ]
                       | let H := fresh "H" in destruct H' as [H' H]; split; [ | exact H || now eauto || now subst ] ].
          repeat first [ match goal with
                         | [ H : ?x == ?y, HR : forall a b, ex (@?P a b) <-> a == b |- _ ]
                           => rewrite <- HR in H
                         | [ HR : forall a b, ex (@?P a b) <-> a == b |- ?x == ?y ]
                           => rewrite <- HR
                         end
                       | progress destruct_head'_ex
                       | progress destruct_head'_and
                       | solve [ eauto ] ].
        Qed.
      End for_interp2.

      Section for_interp.
        Context {base_interp : base_type -> Type}
                (ident_interp : forall t, ident t -> type.interp base_interp t).

        Local Notation UnderLets := (@UnderLets (type.interp base_interp)).

        Fixpoint interp {T} (v : UnderLets T) : T
          := match v with
             | Base v => v
             | UnderLet A x f => let xv := expr.interp ident_interp x in
                                 @interp _ (f xv)
             end.

        Definition interp_related {T1 t} (R : T1 -> type.interp _ t -> Prop) (e : UnderLets T1) (v2 : type.interp _ t) : Prop
          := @interp_related_gen base_interp ident_interp _ T1 t (fun t => type.eqv) R e v2.

        Lemma interp_splice {A B} (x : UnderLets A) (e : A -> UnderLets B)
          : interp (splice x e) = interp (e (interp x)).
        Proof. induction x; cbn [splice interp]; eauto. Qed.

        Lemma interp_splice_list {A B} (x : list (UnderLets A)) (e : list A -> UnderLets B)
          : interp (splice_list x e)
            = interp (e (List.map interp x)).
        Proof.
          revert e; induction x as [|x xs IHx]; intros; cbn [splice_list interp List.map]; [ reflexivity | ].
          rewrite interp_splice, IHx; reflexivity.
        Qed.

        Lemma interp_to_expr {t} (x : UnderLets (expr t))
          : expr.interp ident_interp (to_expr x) = expr.interp ident_interp (interp x).
        Proof. induction x; cbn [expr.interp interp to_expr]; cbv [LetIn.Let_In]; eauto. Qed.

        Lemma interp_of_expr {t} (x : expr t)
          : expr.interp ident_interp (interp (of_expr x)) = expr.interp ident_interp x.
        Proof. induction x; cbn [expr.interp interp of_expr]; cbv [LetIn.Let_In]; eauto. Qed.

        Lemma to_expr_interp_related_iff {t e v}
          : interp_related (expr.interp_related ident_interp (t:=t)) e v
            <-> expr.interp_related ident_interp (UnderLets.to_expr e) v.
        Proof using Type. apply to_expr_interp_related_gen_iff. Qed.

        Lemma of_expr_interp_related_iff {t e v}
          : interp_related (expr.interp_related ident_interp (t:=t)) (UnderLets.of_expr e) v
            <-> expr.interp_related ident_interp e v.
        Proof using Type. apply of_expr_interp_related_gen_iff. Qed.

        Global Instance interp_related_Proper_impl {T1 t}
          : Proper (pointwise_relation _ (pointwise_relation _ Basics.impl) ==> eq ==> eq ==> Basics.impl) (@interp_related T1 t) | 20.
        Proof using Type. apply interp_related_gen_Proper_impl. Qed.

        Global Instance interp_related_Proper_iff {T1 t}
          : Proper (pointwise_relation _ (pointwise_relation _ iff) ==> eq ==> eq ==> iff) (@interp_related T1 t) | 10.
        Proof using Type. apply interp_related_gen_Proper_iff. Qed.

        Lemma splice_interp_related_iff {A B T R x e} {v : type.interp _ T}
          : interp_related R (@UnderLets.splice _ ident _ A B x e) v
            <-> interp_related
                  (fun xv => interp_related R (e xv))
                  x v.
        Proof using Type. apply splice_interp_related_gen_iff. Qed.

        Lemma splice_list_interp_related_iff_gen {A B T R x e1 e2 base} {v : type.interp _ T}
              (He1e2 : forall ls', e1 ls' = e2 (base ++ ls'))
          : interp_related R (@UnderLets.splice_list _ ident _ A B x e1) v
            <-> list_rect
                  (fun _ => list _ -> _ -> Prop)
                  (fun ls v => interp_related R (e2 ls) v)
                  (fun x xs recP ls v
                   => interp_related
                        (fun x' v => recP (ls ++ [x']) v)
                        x
                        v)
                  x
                  base
                  v.
        Proof using Type. now apply splice_list_interp_related_gen_iff_gen. Qed.

        Lemma splice_list_interp_related_iff {A B T R x e} {v : type.interp _ T}
          : interp_related R (@UnderLets.splice_list _ ident _ A B x e) v
            <-> list_rect
                  (fun _ => list _ -> _ -> Prop)
                  (fun ls v => interp_related R (e ls) v)
                  (fun x xs recP ls v
                   => interp_related
                        (fun x' v => recP (ls ++ [x']) v)
                        x
                        v)
                  x
                  nil
                  v.
        Proof using Type. apply splice_list_interp_related_gen_iff. Qed.

        Local Hint Resolve expr.eqv_iff_ex_eqv2 : core.
        Lemma splice_interp_related_of_ex {A B T T' RA RB x e} {v : type.interp _ T}
              {RB_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) RB}
              (HRA_iff : forall v1 v2, (exists v, RA v v1 /\ RA v v2) <-> v1 == v2)
              (HRB_iff : forall v1 v2, (exists v, RB v v1 /\ RB v v2) <-> v1 == v2)
          : (exists ev (xv : type.interp _ T'),
                interp_related RA x xv
                /\ (forall x1 x2,
                       RA x1 x2
                       -> interp_related RB (e x1) (ev x2))
                /\ ev xv == v)
            -> interp_related RB (@UnderLets.splice _ ident _ A B x e) v.
        Proof using Type. now apply splice_interp_related_gen_of_ex. Qed.


        Lemma splice_list_interp_related_of_ex {A B T T' RA RB x e} {v : type.interp _ T}
              {RB_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) RB}
              (HRA_iff : forall v1 v2, (exists v, RA v v1 /\ RA v v2) <-> v1 == v2)
              (HRB_iff : forall v1 v2, (exists v, RB v v1 /\ RB v v2) <-> v1 == v2)
          : (exists ev (xv : list (type.interp _ T')),
                    List.Forall2 (interp_related RA) x xv
                    /\ (forall x1 x2,
                           List.length x2 = List.length xv
                           -> List.Forall2 RA x1 x2
                           -> interp_related RB (e x1) (ev x2))
                    /\ ev xv == v)
            -> interp_related RB (@UnderLets.splice_list _ ident _ A B x e) v.
        Proof using Type. now apply splice_list_interp_related_gen_of_ex. Qed.

        Lemma list_rect_interp_related {A B Pnil Pcons ls B' Pnil' Pcons' ls' R}
              (Hnil : interp_related R Pnil Pnil')
              (Hcons : forall x x',
                  expr.interp_related ident_interp x x'
                  -> forall l l',
                    List.Forall2 (expr.interp_related ident_interp) l l'
                    -> forall rec rec',
                      interp_related R rec rec'
                      -> interp_related R (Pcons x l rec) (Pcons' x' l' rec'))
              (Hls : List.Forall2 (expr.interp_related ident_interp (t:=A)) ls ls')
          : interp_related
              R
              (list_rect
                 (fun _ : list _ => UnderLets B)
                 Pnil
                 Pcons
                 ls)
              (list_rect
                 (fun _ : list _ => type.interp _ B')
                 Pnil'
                 Pcons'
                 ls').
        Proof using Type. now apply list_rect_interp_related_gen. Qed.

        Lemma list_rect_arrow_interp_related {A B C Pnil Pcons ls x B' C' Pnil' Pcons' ls' x' R}
              {R' : B -> B' -> Prop}
              (Hnil : forall x x', R' x x' -> interp_related R (Pnil x) (Pnil' x'))
              (Hcons : forall x x',
                  expr.interp_related ident_interp x x'
                  -> forall l l',
                    List.Forall2 (expr.interp_related ident_interp) l l'
                    -> forall rec rec',
                      (forall v v', R' v v' -> interp_related R (rec v) (rec' v'))
                      -> forall v v',
                        R' v v'
                        -> interp_related R (Pcons x l rec v) (Pcons' x' l' rec' v'))
              (Hls : List.Forall2 (expr.interp_related ident_interp (t:=A)) ls ls')
              (Hx : R' x x')
          : interp_related
              R
              (list_rect
                 (fun _ : list _ => B -> UnderLets C)
                 Pnil
                 Pcons
                 ls
                 x)
              (list_rect
                 (fun _ : list _ => B' -> type.interp _ C')
                 Pnil'
                 Pcons'
                 ls'
                 x').
        Proof using Type. eapply list_rect_arrow_interp_related_gen; now eauto. Qed.

        Lemma nat_rect_interp_related {A PO PS n A' PO' PS' n' R}
              (Hnil : interp_related R PO PO')
              (Hcons : forall n rec rec',
                  interp_related R rec rec'
                  -> interp_related R (PS n rec) (PS' n rec'))
              (Hn : n = n')
          : interp_related
              R
              (nat_rect (fun _ => UnderLets A) PO PS n)
              (nat_rect (fun _ => type.interp _ A') PO' PS' n').
        Proof using Type. now apply nat_rect_interp_related_gen. Qed.

        Lemma nat_rect_arrow_interp_related {A B PO PS n x A' B' PO' PS' n' x' R}
              {R' : A -> A' -> Prop}
              (Hnil : forall x x', R' x x' -> interp_related R (PO x) (PO' x'))
              (Hcons : forall n rec rec',
                  (forall x x', R' x x' -> interp_related R (rec x) (rec' x'))
                  -> forall x x',
                    R' x x'
                    -> interp_related R (PS n rec x) (PS' n rec' x'))
              (Hn : n = n')
              (Hx : R' x x')
          : interp_related
              R
              (nat_rect (fun _ => A -> UnderLets B) PO PS n x)
              (nat_rect (fun _ => A' -> type.interp _ B') PO' PS' n' x').
        Proof using Type. eapply nat_rect_arrow_interp_related_gen; now eauto. Qed.

        Lemma interp_related_Proper_impl_same_UnderLets {A B B' R1 R2 e v f}
              (HR1_iff : forall v1 v2, (exists v, R1 v v1 /\ R1 v v2) <-> v1 == v2)
              (HR2_iff : forall v1 v2, (exists v, R2 v v1 /\ R2 v v2) <-> v1 == v2)
              (HR : forall e v, (R1 e v : Prop) -> (R2 e (f v) : Prop))
          : @interp_related A B R1 e v
            -> @interp_related A B' R2 e (f v).
        Proof using Type. now apply interp_related_gen_Proper_impl_same_UnderLets. Qed.

        Lemma eqv_of_interp_related2 {T1 t R e v1 v2}
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : @interp_related T1 t R e v1
            -> @interp_related T1 t R e v2
            -> v1 == v2.
        Proof using Type. now apply eqv_of_interp_related_gen. Qed.

        Lemma eqv_iff_interp_related {T1 t R}
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : forall v1 v2,
            (exists e, @interp_related T1 t R e v1
                       /\ @interp_related T1 t R e v2)
            <-> @type.eqv t v1 v2.
        Proof using Type. now apply eqv_iff_interp_related_gen. Qed.

        Lemma eqv_iff_interp_related1 {T1 t R}
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : forall v,
            (exists e, @interp_related T1 t R e v)
            <-> @type.eqv t v v.
        Proof using Type. now apply eqv_iff_interp_related_gen1. Qed.

        Global Instance interp_related_Proper_eqv_impl {T1 t R}
              {R_Proper : Proper (eq ==> type.eqv ==> Basics.impl) R}
          : Proper (eq ==> type.eqv ==> Basics.impl) (@interp_related T1 t R) | 20.
        Proof using Type. now apply interp_related_gen_Proper_eqv_impl. Qed.

        Global Instance interp_related_Proper_eqv_flip_impl {T1 t R}
               {R_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) R}
          : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) (@interp_related T1 t R) | 30.
        Proof using Type. now apply interp_related_gen_Proper_eqv_flip_impl. Qed.

        Global Instance interp_related_Proper_eqv_iff {T1 t R}
              {R_Proper : Proper (eq ==> type.eqv ==> iff) R}
          : Proper (eq ==> type.eqv ==> iff) (@interp_related T1 t R) | 10.
        Proof using Type. now apply interp_related_gen_Proper_eqv_iff. Qed.

        Lemma eqv_of_interp_related {t e v}
          : interp_related (expr.interp_related (@ident_interp)) e v
            -> @type.eqv t (expr.interp ident_interp (interp e)) v.
        Proof using Type.
          (** speed up tc inference *)
          unshelve epose proof (_ : forall t v, Proper (type.eqv ==> iff) (@interp_related _ t (expr.interp_related ident_interp) v)); [].
          induction e; cbn [interp_related interp_related_gen interp type.related]; intros; destruct_head'_ex; destruct_head'_and; subst.
          { now apply expr.eqv_of_interp_related. }
          { match goal with
            | [ H : _ == ?x, H' : context[?x] |- _ ]
              => is_var x; setoid_rewrite <- H in H'; setoid_subst x
            end.
            repeat match goal with H : _ |- _ => apply H end.
            now apply expr.eqv_of_interp_related. }
        Qed.
      End for_interp.

      Section for_interp2'.
        Context {base_interp1 base_interp2 : base_type -> Type}
                {ident_interp1 : forall t, ident t -> type.interp base_interp1 t}
                {ident_interp2 : forall t, ident t -> type.interp base_interp2 t}.

        Lemma wf_interp_Proper {T1 T2}
              {P : list { t : type & type.interp base_interp1 t * type.interp base_interp2 t }%type -> T1 -> T2 -> Prop}
              {G v1 v2}
              (Hwf : @wf _ _ T1 T2 P G v1 v2)
          : exists seg, P (seg ++ G) (interp ident_interp1 v1) (interp ident_interp2 v2).
        Proof using Type.
          induction Hwf; [ exists nil; cbn [List.app]; assumption | ].
          let H := match goal with H : forall v1 v2, ex _ |- _ => H end in
          edestruct H as [seg ?]; eexists (seg ++ [_]).
          rewrite <- List.app_assoc; cbn [List.app].
          eassumption.
        Qed.
      End for_interp2'.

      Section with_var2_for_interp.
        Context {base_interp : base_type -> Type}
                {ident_interp : forall t, ident t -> type.interp base_interp t}
                {var1 var2 : type -> Type}.

        Local Hint Resolve expr.eqv_iff_interp_related_gen : core.
        Lemma flat_map_interp_related_iff
              {T1 t} {f f' R'' R' R e v}
              {R_Proper : Proper (eq ==> type.eqv ==> Basics.flip Basics.impl) R}
              (HR'_iff : forall t v1 v2, (exists v, R' t v v1 /\ R' t v v2) <-> v1 == v2)
              (HR''_iff : forall t v1 v2, (exists v, R'' t v v1 /\ R'' t v v2) <-> v1 == v2)
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
              (*
              (HRB_iff : forall v1 v2, (exists v, RB v v1 /\ RB v v2) <-> v1 == v2)
*)
              (Hf : forall t e v, expr.interp_related_gen ident_interp R'' e v -> interp_related_gen ident_interp R' (expr.interp_related_gen ident_interp R') (f t e) v)
              (Hf' : forall t e v, R' t e v -> R'' t (f' t e) v)
              (He : @interp_related_gen _ ident_interp _ _ _ R'' R e v)
          : @interp_related_gen
              _ ident_interp _ _ t R' R
              (@flat_map _ ident var1 ident var2 f f' T1 e)
              v.
        Proof using Type.
          generalize dependent v; induction e as [|? ? ? IHe]; cbn [flat_map interp_related_gen] in *; intros; [ assumption | ].
          repeat first [ progress destruct_head'_ex
                       | progress destruct_head'_and
                       | progress subst
                       | eapply splice_interp_related_gen_of_ex; [ now eauto .. | ];
                         (do 2 eexists; repeat apply conj);
                         [ eapply Hf | | eassumption ]
                       | solve [ auto ]
                       | progress intros
                       | match goal with
                         | [ |- interp_related_gen _ _ _ (UnderLet _ _) (?f ?x) ]
                           => cbn [interp_related_gen]; (exists f, x; repeat apply conj);
                              [ assumption | | try reflexivity ]
                         end ].
          (* saturate with interp_related_gen -> interp -> R *)
          repeat match goal with
                 | [ H : context G[interp_related_gen _ _ _] |- _ ]
                   => let rep := open_constr:(fun _ v => v == v) in
                      let G' := context G[rep] in
                      let G' := (eval cbv beta in G') in
                      unique assert G';
                        [ intros; eapply eqv_of_interp_related_gen; revgoals; [ eapply H | eapply H | eassumption .. ]; eassumption
                        | ]
                 | [ H : context G[expr.interp_related_gen _ _] |- _ ]
                   => let rep := open_constr:(fun _ v => v == v) in
                      let G' := context G[rep] in
                      let G' := (eval cbv beta in G') in
                      unique assert G';
                        [ intros; eapply expr.eqv_of_interp_related_gen; revgoals; [ eapply H | eapply H | eassumption .. ]; eassumption
                        | ]
                 | [ HR : forall t a b, ex (@?P t a b) <-> a == b, H : ?x == ?y |- _ ]
                   => let T := (eval cbv beta in (ex (P _ x y))) in
                      unique assert T by now rewrite <- HR in H
                 | [ HR : forall a b, ex (@?P a b) <-> a == b, H : ?x == ?y |- _ ]
                   => let T := (eval cbv beta in (ex (P x y))) in
                      unique assert T by now rewrite <- HR in H
                 end.
          repeat first [ progress destruct_head'_ex
                       | progress destruct_head'_and
                       | solve [ eauto ] ].
        Qed.
      End with_var2_for_interp.
    End with_ident.

    Section reify.
      Context {base : Type}.
      Local Notation base_type := (@base.type base).
      Local Notation type := (@type.type base_type).
      Context {ident : type -> Type}
              {base_interp : base -> Type}
              {base_beq : base -> base -> bool}
              {reflect_base_beq : Reflect.reflect_rel (@eq base) base_beq}
              {try_make_transport_base_type_cps : @type.try_make_transport_cpsT base}
              {invertIdent : @InvertIdentT base base_interp ident}
              {buildIdent : @ident.BuildIdentT base base_interp ident}
              {buildInvertIdentCorrect : BuildInvertIdentCorrectT}
              {try_make_transport_base_cps_correct : type.try_make_transport_cps_correctT base}.
      Local Notation UnderLets := (@UnderLets base_type ident).
      Context (ident_is_var_like : forall t, ident t -> bool).
      Let type_base (x : base) : @base.type base := base.type.type_base x.
      Let base' {bt} (x : Compilers.base.type bt) : type.type _ := type.base x.
      Local Coercion base' : base.type >-> type.type.
      Local Coercion type_base : base >-> base.type.

      Section with_var.
        Context {var1 var2 : type -> Type}.
        Local Notation expr1 := (@expr.expr base_type ident var1).
        Local Notation expr2 := (@expr.expr base_type ident var2).
        Local Notation UnderLets1 := (@UnderLets.UnderLets base_type ident var1).
        Local Notation UnderLets2 := (@UnderLets.UnderLets base_type ident var2).

        Local Ltac wf_reify_and_let_binds_base_cps_t_step Hk :=
          first [ lazymatch goal with
                  | [ H : expr.wf _ ?e1 ?e2, H' : reflect_list ?e1 = Some _, H'' : reflect_list ?e2 = None |- _ ]
                    => apply expr.wf_reflect_list in H; rewrite H', H'' in H; exfalso; clear -H; intuition congruence
                  | [ H : expr.wf _ ?e1 ?e2, H' : reflect_list ?e2 = Some _, H'' : reflect_list ?e1 = None |- _ ]
                    => apply expr.wf_reflect_list in H; rewrite H', H'' in H; exfalso; clear -H; intuition congruence
                  | [ H : expr.wf _ (reify_list _) (reify_list _) |- _ ] => apply expr.wf_reify_list in H
                  | [ H : List.Forall2 _ ?xs ?ys |- _ ]
                    => match xs with nil => idtac | _::_ => idtac end;
                       match ys with nil => idtac | _::_ => idtac end;
                       inversion H; clear H
                  end
                | progress subst
                | progress destruct_head' False
                | progress expr.inversion_wf_constr
                | progress expr.inversion_expr
                | progress expr.invert_subst
                | progress destruct_head'_sig
                | progress destruct_head'_ex
                | progress destruct_head'_and
                | progress inversion_type
                | progress cbn [eq_rect f_equal f_equal2 type.decode fst snd projT1 projT2 Option.bind combine list_rect length] in *
                | progress cbv [CPSNotations.cps_option_bind CPSNotations.cpsreturn CPSNotations.cpsbind CPSNotations.cpscall id] in *
                | progress rewrite_type_transport_correct
                | progress type_beq_to_eq
                | discriminate
                | congruence
                | apply Hk
                | exists nil; reflexivity
                | eexists (cons _ nil); reflexivity
                | rewrite app_assoc; eexists; reflexivity
                | progress wf_safe_t
                | match goal with
                  | [ H : _ = _ :> ident _ |- _ ] => inversion H; clear H
                  end
                | progress inversion_option
                | progress break_innermost_match_hyps
                | progress expr.inversion_wf_one_constr
                | progress expr.invert_match_step
                | match goal with |- wf _ _ _ _ => constructor end
                | match goal with
                  | [ H : context[wf _ _ _ _] |- wf _ _ _ _ ] => apply H; eauto with nocore
                  | [ H : Forall2 (expr.wf _) ?xs ?ys |- Forall2 (expr.wf _) ?xs ?ys ]
                    => eapply Forall2_Proper_impl; [ .. | exact H ]; repeat intro; try reflexivity
                  end
                | progress wf_unsafe_t_step
                | match goal with
                  | [ H : context[match Compilers.reify_list ?ls with _ => _ end] |- _ ]
                    => is_var ls; destruct ls; rewrite ?expr.reify_list_cons, ?expr.reify_list_nil in H
                  | [ H : SubstVarLike.is_recursively_var_or_ident _ _ = _ |- _ ] => clear H
                  | [ H : forall x y, @?A x y \/ @?B x y -> @?C x y |- _ ]
                    => pose proof (fun x y pf => H x y (or_introl pf));
                       pose proof (fun x y pf => H x y (or_intror pf));
                       clear H
                  end ].
        Local Ltac wf_reify_and_let_binds_base_cps_t Hk := repeat wf_reify_and_let_binds_base_cps_t_step Hk.

        Lemma wf_reify_and_let_binds_base_cps {t : base_type} {T1 T2} (e1 : expr1 (type.base t)) (e2 : expr2 (type.base t))
              (k1 : expr1 (type.base t) -> UnderLets1 T1) (k2 : expr2 (type.base t) -> UnderLets2 T2)
              (P : _ -> _ -> _ -> Prop) G
              (Hwf : expr.wf G e1 e2)
              (Hk : forall G' e1 e2, (exists seg, G' = seg ++ G) -> expr.wf G' e1 e2 -> wf P G' (k1 e1) (k2 e2))
          : wf P G (reify_and_let_binds_base_cps ident_is_var_like e1 T1 k1) (reify_and_let_binds_base_cps ident_is_var_like e2 T2 k2).
        Proof.
          generalize dependent G; induction t; cbn [reify_and_let_binds_base_cps]; intros;
            cbv [option_rect];
            try erewrite !SubstVarLike.wfT_is_recursively_var_or_ident by eassumption;
            break_innermost_match; wf_reify_and_let_binds_base_cps_t Hk; eauto.
          all: repeat match goal with H : list (sigT _) |- _ => generalize dependent H end.
          all: generalize dependent k1; generalize dependent k2.
          all: lazymatch goal with
               | [ |- context[List.Forall2 _ ?l1 ?l2] ]
                 => is_var l1; is_var l2; generalize dependent l2; induction l1; intro l2; destruct l2; intros
               end;
            wf_reify_and_let_binds_base_cps_t Hk.
        Qed.

        Lemma wf_let_bind_return {t} (e1 : expr1 t) (e2 : expr2 t)
              G
              (Hwf : expr.wf G e1 e2)
          : expr.wf G (let_bind_return ident_is_var_like e1) (let_bind_return ident_is_var_like e2).
        Proof.
          generalize dependent G; induction t; intros; cbn [let_bind_return]; cbv [invert_Abs];
            wf_safe_t;
            expr.invert_match; expr.inversion_wf; try solve [ wf_t ].
          { apply wf_to_expr.
            pose (P := fun t => { e1e2 : expr1 t * expr2 t | expr.wf G (fst e1e2) (snd e1e2) }).
            pose ((exist _ (e1, e2) Hwf) : P _) as pkg.
            change e1 with (fst (proj1_sig pkg)).
            change e2 with (snd (proj1_sig pkg)).
            clearbody pkg; clear Hwf e1 e2.
            type.generalize_one_eq_var pkg; subst P; destruct pkg as [ [e1 e2] Hwf ].
            cbn [fst snd proj1_sig proj2_sig] in *.
            repeat match goal with
                   | [ |- context[proj1_sig (rew [fun t => @sig (@?A t) (@?P t)] ?pf in exist ?P0 ?x ?p)] ]
                     => progress replace (proj1_sig (rew pf in exist P0 x p)) with (rew [A] pf in x) by (case pf; reflexivity)
                   | [ |- context[fst (rew [fun t => @prod (@?A t) (@?B t)] ?pf in pair ?x ?y)] ]
                     => progress replace (fst (rew pf in pair x y)) with (rew [A] pf in x) by (case pf; reflexivity)
                   | [ |- context[snd (rew [fun t => @prod (@?A t) (@?B t)] ?pf in pair ?x ?y)] ]
                     => progress replace (fst (rew pf in pair x y)) with (rew [B] pf in y) by (case pf; reflexivity)
                   end.
            assert (H' : t = match t' with type.base t' => t' | _ => t end) by (subst; reflexivity).
            revert pf.
            rewrite H'; clear H'.
            induction Hwf; break_innermost_match; break_innermost_match_hyps;
              repeat first [ progress intros
                           | progress type.inversion_type
                           | progress base.type.inversion_type
                           | progress wf_safe_t
                           | progress cbn [of_expr fst snd splice eq_rect type.decode f_equal] in *
                           | match goal with
                             | [ H : forall pf : ?x = ?x, _ |- _ ] => specialize (H eq_refl)
                             | [ H : forall x y (pf : ?a = ?a), _ |- _ ] => specialize (fun x y => H x y eq_refl)
                             | [ |- wf _ _ _ _ ] => constructor
                             end
                           | solve [ eauto ]
                           | apply wf_reify_and_let_binds_base_cps ]. }
        Qed.
      End with_var.

      Section with_interp.
        Context {ident_interp : forall t, ident t -> type.interp (base.interp base_interp) t}
                {ident_interp_Proper : forall t : type, Proper (eq ==> type.eqv) (ident_interp t)}.
        Context {buildInterpIdentCorrect : ident.BuildInterpIdentCorrectT ident_interp}.
        Local Notation interp := (expr.interp (@ident_interp)).
        (*Local Notation Interp := (@expr.Interp _ _ _ (@ident_interp)).*)

        Lemma interp_reify_and_let_binds_base_cps
              {t e T k}
              (P : T -> Prop)
              (Hk : forall e', interp e' = interp e -> P (UnderLets.interp (@ident_interp) (k e')))
          : P (UnderLets.interp (@ident_interp) (reify_and_let_binds_base_cps ident_is_var_like (t:=t) e T k)).
        Proof using buildInvertIdentCorrect try_make_transport_base_cps_correct.
          clear buildInterpIdentCorrect.
          revert T k P Hk; induction t; cbn [reify_and_let_binds_base_cps]; intros;
            cbv [option_rect]; break_innermost_match;
            expr.invert_subst; cbn [type.related UnderLets.interp fst snd expr.interp] in *; subst; eauto;
              repeat first [ progress intros
                           | reflexivity
                           | progress cbn [expr.interp List.map]
                           | apply (f_equal2 (@pair _ _))
                           | apply (f_equal2 (@cons _))
                           | apply (f_equal (@Some _))
                           | match goal with
                             | [ H : _ |- _ ] => apply H; clear H
                             | [ H : context[interp (reify_list _)] |- _ ]
                               => rewrite expr.interp_reify_list in H
                             | [ H : SubstVarLike.is_recursively_var_or_ident _ _ = _ |- _ ] => clear H
                             | [ |- ?Q (UnderLets.interp _ (list_rect ?P ?X ?Y ?ls ?k)) ]
                               => is_var ls; is_var k;
                                  generalize dependent k; induction ls; cbn [list_rect];
                                  [ | generalize dependent (list_rect P X Y) ]; intros
                             | [ |- ?x = ?y :> unit ] => destruct x, y; reflexivity
                             | [ |- context[reify_list (_ :: _)] ] => rewrite expr.reify_list_cons
                             end
                           | progress cbn [type.interp base.interp] in *
                           | congruence ].
        Qed.

        Lemma interp_reify_and_let_binds_base
              {t e}
          : interp (UnderLets.interp (@ident_interp) (reify_and_let_binds_base_cps ident_is_var_like (t:=t) e _ UnderLets.Base))
            = interp e.
        Proof using buildInvertIdentCorrect try_make_transport_base_cps_correct.
          eapply interp_reify_and_let_binds_base_cps; cbn [UnderLets.interp].
          trivial.
        Qed.

        Local Ltac interp_to_expr_reify_and_let_binds_base_cps_t Hk :=
          repeat first [ progress subst
                       | progress destruct_head' False
                       | progress destruct_head'_and
                       | progress destruct_head' iff
                       | progress specialize_by_assumption
                       | progress expr.inversion_wf_constr
                       | progress expr.inversion_expr
                       | progress expr.invert_subst
                       | progress destruct_head'_sig
                       | progress destruct_head'_ex
                       | progress destruct_head'_and
                       | progress inversion_type
                       | progress cbn [eq_rect f_equal f_equal2 type.decode fst snd projT1 projT2 invert_pair Option.bind to_expr expr.interp type.eqv length list_rect combine In] in *
                       | progress cbv [CPSNotations.cps_option_bind CPSNotations.cpsreturn CPSNotations.cpsbind CPSNotations.cpscall id] in *
                       | progress rewrite_type_transport_correct
                       | progress type_beq_to_eq
                       | discriminate
                       | congruence
                       | apply Hk
                       | exists nil; reflexivity
                       | eexists (cons _ nil); reflexivity
                       | rewrite app_assoc; eexists; reflexivity
                       | rewrite expr.reify_list_cons
                       | rewrite expr.reify_list_nil
                       | progress interp_safe_t
                       | match goal with
                         | [ H : _ = _ :> ident _ |- _ ] => inversion H; clear H
                         | [ H : forall t v1 v2, In _ _ -> _ == _, H' : In _ _ |- _ ] => apply H in H'
                         end
                       | progress inversion_option
                       | progress break_innermost_match_hyps
                       | progress expr.inversion_wf_one_constr
                       | progress expr.invert_match_step
                       | match goal with
                         | [ |- ?R' (expr.interp _ ?e1) (expr.interp _ ?e2) ]
                           => solve [ unshelve eapply (expr.wf_interp_Proper_gen1 (R:=fun _ => eq) _ _ e1 e2); shelve_unifiable; eauto ]
                         | [ H : context[reflect_list (reify_list _)] |- _ ] => rewrite expr.reflect_reify_list in H
                         | [ H : forall x y, @?A x y \/ @?B x y -> @?C x y |- _ ]
                           => pose proof (fun x y pf => H x y (or_introl pf));
                              pose proof (fun x y pf => H x y (or_intror pf));
                              clear H
                         | [ H : List.Forall2 _ ?xs ?ys |- _ ]
                           => match xs with nil => idtac | _::_ => idtac end;
                              match ys with nil => idtac | _::_ => idtac end;
                              inversion H; clear H
                         | [ |- @eq unit ?x ?y ] => case x; case y; reflexivity
                         end
                       | progress interp_unsafe_t_step
                       | match goal with
                         | [ H : expr.wf _ (reify_list _) ?e |- _ ]
                           => is_var e; destruct (reflect_list e) eqn:?; expr.invert_subst;
                              [ rewrite expr.wf_reify_list in H | apply expr.wf_reflect_list in H ]
                         | [ H : SubstVarLike.is_recursively_var_or_ident _ _ = _ |- _ ] => clear H
                         | [ H : context[expr.interp _ _ = _] |- expr.interp _ (to_expr _) = ?k2 _ ]
                           => erewrite H; clear H;
                              [ match goal with
                                | [ |- ?k (expr.interp ?ii ?e) = ?k' ?v ]
                                  => has_evar e;
                                     let p := fresh in
                                     set (p := expr.interp ii e);
                                     match v with
                                     | context G[expr.interp ii ?e']
                                       => unify e e'; let v' := context G[p] in change (k p = k' v')
                                     end;
                                     clearbody p; reflexivity
                                end
                              | .. ]
                         end ].

        Lemma interp_to_expr_reify_and_let_binds_base_cps {t : base_type} {t' : base_type} (e1 : expr (type.base t)) (e2 : expr (type.base t))
              G
              (HG : forall t v1 v2, List.In (existT _ t (v1, v2)) G -> v1 == v2)
              (Hwf : expr.wf G e1 e2)
              (k1 : expr (type.base t) -> UnderLets _ (expr (type.base t')))
              (k2 : base.interp base_interp t -> base.interp base_interp t')
              (Hk : forall e1 v, interp e1 == v -> interp (to_expr (k1 e1)) == k2 v)
          : interp (to_expr (reify_and_let_binds_base_cps ident_is_var_like e1 _ k1)) == k2 (interp e2).
        Proof using buildInvertIdentCorrect ident_interp_Proper try_make_transport_base_cps_correct.
          generalize dependent G; generalize dependent t'; induction t; cbn [reify_and_let_binds_base_cps]; intros;
            cbv [option_rect];
            try erewrite !SubstVarLike.wfT_is_recursively_var_or_ident by eassumption;
            break_innermost_match; interp_to_expr_reify_and_let_binds_base_cps_t Hk.
          all: repeat match goal with H : list (sigT _) |- _ => generalize dependent H end.
          all: generalize dependent k1; generalize dependent k2.
          all: lazymatch goal with
               | [ |- context[List.Forall2 _ ?l1 ?l2 ] ]
                 => is_var l1; is_var l2; generalize dependent l2; induction l1; intro l2; destruct l2; intros
               end;
            interp_to_expr_reify_and_let_binds_base_cps_t Hk.
        Qed.

        Lemma interp_let_bind_return {t} (e1 e2 : expr t)
              G
              (HG : forall t v1 v2, List.In (existT _ t (v1, v2)) G -> v1 == v2)
              (Hwf : expr.wf G e1 e2)
          : interp (let_bind_return ident_is_var_like e1) == interp e2.
        Proof using buildInvertIdentCorrect ident_interp_Proper try_make_transport_base_cps_correct.
          generalize dependent G; induction t; intros; cbn [let_bind_return type.eqv expr.interp] in *; cbv [invert_Abs respectful] in *;
            repeat first [ progress wf_safe_t
                         | progress expr.invert_subst
                         | progress expr.invert_match
                         | progress expr.inversion_wf
                         | progress break_innermost_match_hyps
                         | progress destruct_head'_False
                         | solve [ wf_t ]
                         | match goal with
                           | [ H : _ |- expr.interp _ (let_bind_return _ ?e0) == expr.interp _ ?e ?v ]
                             => eapply (H e0 (e @ $$v)%expr (cons _ _)); [ .. | solve [ wf_t ] ]; solve [ wf_t ]
                           | [ H : _ |- expr.interp _ (let_bind_return _ ?e0) == expr.interp _ ?e ?v ]
                             => cbn [expr.interp]; eapply H; [ | solve [ wf_t ] ]; solve [ wf_t ]
                           end ];
            [].
          { epose (P := fun t => { e1e2 : expr t * expr t | expr.wf G (fst e1e2) (snd e1e2) }).
            pose ((exist _ (e1, e2) Hwf) : P _) as pkg.
            change e1 with (fst (proj1_sig pkg)).
            change e2 with (snd (proj1_sig pkg)).
            clearbody pkg; clear Hwf e1 e2.
            type.generalize_one_eq_var pkg; subst P; destruct pkg as [ [e1 e2] Hwf ].
            cbn [fst snd proj1_sig proj2_sig] in *.
            repeat match goal with
                   | [ |- context[proj1_sig (rew [fun t => @sig (@?A t) (@?P t)] ?pf in exist ?P0 ?x ?p)] ]
                     => progress replace (proj1_sig (rew pf in exist P0 x p)) with (rew [A] pf in x) by (case pf; reflexivity)
                   | [ |- context[fst (rew [fun t => @prod (@?A t) (@?B t)] ?pf in pair ?x ?y)] ]
                     => progress replace (fst (rew pf in pair x y)) with (rew [A] pf in x) by (case pf; reflexivity)
                   | [ |- context[snd (rew [fun t => @prod (@?A t) (@?B t)] ?pf in pair ?x ?y)] ]
                     => progress replace (fst (rew pf in pair x y)) with (rew [B] pf in y) by (case pf; reflexivity)
                   end.
            assert (H' : t = match t' with type.base t' => t' | _ => t end) by (subst; reflexivity).
            revert pf.
            rewrite H'; clear H'.
            induction Hwf; break_innermost_match; break_innermost_match_hyps;
              repeat first [ progress intros
                           | progress type.inversion_type
                           | progress base.type.inversion_type
                           | progress wf_safe_t
                           | progress cbn [of_expr fst snd splice eq_rect type.decode f_equal to_expr] in *
                           | match goal with
                             | [ H : forall pf : ?x = ?x, _ |- _ ] => specialize (H eq_refl)
                             | [ H : forall x (pf : ?a = ?a), _ |- _ ] => specialize (fun x => H x eq_refl)
                             | [ H : forall x y (pf : ?a = ?a), _ |- _ ] => specialize (fun x y => H x y eq_refl)
                             | [ H : forall x y z (pf : ?a = ?a), _ |- _ ] => specialize (fun x y z => H x y z eq_refl)
                             | [ |- context[(expr_let x := _ in _)%expr] ] => progress cbn [expr.interp]; cbv [LetIn.Let_In]
                             | [ H : context[expr.interp _ _ = expr.interp _ _] |- expr.interp _ _ = expr.interp _ _ ]
                               => eapply H; eauto with nocore
                             end
                           | solve [ eauto ]
                           | solve [ eapply expr.wf_interp_Proper_gen1; eauto ] ].
            all: eapply interp_to_expr_reify_and_let_binds_base_cps with (k1:=Base) (k2:=(fun x => x)); eauto; wf_safe_t. }
        Qed.

        Inductive DynList := DynNil | DynCons {T1 T2} (v1 : T1) (v2 : T2) (ls : DynList).
        Local Ltac remap_vars x ctx :=
          lazymatch ctx with
          | context[DynCons x ?y] => y
          | _
            => lazymatch x with
               | ?f ?x
                 => let f := remap_vars f ctx in
                    let x := remap_vars x ctx in
                    constr:(f x)
               | _ => x
               end
          end.
        Local Ltac pull_interp T :=
          let T := (eval cbv beta in T) in
          lazymatch T with
          | forall (x y : type.interp ?bi ?t), @?P x
            => pull_interp (forall x, P x)
          | forall (x y : type.interp ?bi ?t), @?P y
            => pull_interp (forall x, P y)
          | forall x : type.interp ?bi ?t, @?P x
            => let y := fresh "x" in
               constr:(forall y : type.interp bi t,
                          ltac:(let v := pull_interp (P y) in
                                exact v))
          | forall (x : ?A) (y : type.interp ?bi ?t), @?P x y
            => pull_interp (forall y x, P x y)
          | forall (x : ?A), @?P x
            => let x := fresh "x" in
               let T' := constr:(forall x : A,
                                    ltac:(let v := pull_interp (P x) in exact v)) in
               lazymatch T' with
               | T => T
               | _ => pull_interp T'
               end
          | ?T => T
          end.
        Local Ltac uncurry_to_ex T :=
          let T := (eval cbv beta in T) in
          let default _
              := lazymatch T with
                 | forall x : ?A, @?B x
                   => let y := fresh "x" in
                      constr:(forall y : A,
                                 ltac:(let v := uncurry_to_ex (B y) in
                                       exact v))
                 | ?T => T
                 end in
          lazymatch T with
          | ?A -> ?B => let B := uncurry_to_ex B in constr:(A -> B)
          | forall (x : ?A), @?B x -> @?C x
            => lazymatch C with
               | fun _ => ?C
                 => uncurry_to_ex (ex B -> C)
               | _ => default ()
               end
          | _ => default ()
          end.
        Local Ltac interp_related_to_eqv T ctx :=
          let recr T := interp_related_to_eqv T ctx in
          let mk t x := let y := remap_vars x ctx in
                        constr:(@type.eqv t x y) in
          lazymatch eval cbv beta in T with
          | expr.interp_related _ (t:=?t) _ ?x => mk t x
          | expr.interp_related_gen _ _ (t:=?t) _ ?x => mk t x
          | interp_related _ _ (t:=?t) _ ?x => mk t x
          | interp_related_gen _ _ _ (t:=?t) _ ?x => mk t x
          | (exists e, expr.interp_related _ (t:=?t) e ?x /\ expr.interp_related _ e ?y) -> ?B
            => let B := recr B in
               constr:(@type.eqv t x y -> B)
          | (exists e, expr.interp_related_gen _ _ (t:=?t) e ?x /\ expr.interp_related_gen _ _ e ?y) -> ?B
            => let B := recr B in
               constr:(@type.eqv t x y -> B)
          | (exists e, interp_related _ _ (t:=?t) e ?x /\ interp_related _ _ e ?y) -> ?B
            => let B := recr B in
               constr:(@type.eqv t x y -> B)
          | (exists e, interp_related_gen _ _ _ (t:=?t) e ?x /\ interp_related _ _ e ?y) -> ?B
            => let B := recr B in
               constr:(@type.eqv t x y -> B)
          | ?A -> ?B
            => let B := recr B in
               let default := constr:(A -> B) in
               lazymatch A with
               | ?P ?x
                 => let y := remap_vars x ctx in
                    let res := constr:(P x /\ P y -> B) in
                    lazymatch P with
                    | expr.interp_related_gen _ _ _ => res
                    | expr.interp_related _ _ => res
                    | interp_related_gen _ _ _ _ => res
                    | interp_related _ _ _ => res
                    | _ => default
                    end
               | _ => default
               end
          | forall x : type.interp ?bi ?t, @?B x
            => let x' := fresh "x" in
               let y' := fresh "y" in
               lazymatch
                 constr:(forall (x' y' : type.interp bi t),
                            ltac:(let v := interp_related_to_eqv (B x') (DynCons x' y' ctx) in
                                  exact v))
               with
               | forall x y, @?P x => (eval cbv beta in (forall x, P x))
               | forall x y, @?P y => (eval cbv beta in (forall x, P x))
               | ?P => P
               end
          | forall x : ?A, @?B x
            => let y := fresh "x" in
               constr:(forall y : A,
                          ltac:(let v := recr (B y) in
                                exact v))
          | ?T => T
          end.
        Local Ltac prove_interp_related_to_eqv :=
          cbv beta iota zeta;
          lazymatch goal with
          | [ |- ?A -> ?A ] => exact (fun x => x)
          | [ |- (forall x0 : type.interp _ ?A, _) /\ (forall x1 : type.interp _ ?A, _) -> (forall (x y : type.interp _ ?A), _) ]
            => let x := fresh "x" in
               let y := fresh "y" in
               let H1 := fresh in
               let H2 := fresh in
               intros [H1 H2] x y; specialize (H1 x); specialize (H2 y);
               generalize (conj H1 H2); clear H1 H2;
               prove_interp_related_to_eqv
          | [ |- (forall (x y : ?A), _) -> (forall (x' y' : ?A), _) ]
            => let x := fresh "x" in
               let y := fresh "y" in
               let H := fresh in
               intros H x y; specialize (H x y); revert H;
               prove_interp_related_to_eqv
          | [ |- (forall (x : ?A), _) -> (forall (x' y' : ?A), _) ]
            => let x := fresh "x" in
               let y := fresh "y" in
               let H := fresh in
               intros H x y; generalize (conj (H x) (H y)); clear H;
               prove_interp_related_to_eqv
          | [ |- (forall x : ?A, _) -> (forall y : ?A, _) ]
            => let x := fresh "x" in
               let H := fresh in
               intros H x; specialize (H x); revert H;
               prove_interp_related_to_eqv
          | [ |- (?A -> ?A') /\ (?B -> ?B') -> (?C /\ ?D -> ?E) ]
            => let H'1 := fresh in
               let H'2 := fresh in
               cut ((C -> A) /\ (D -> B));
               [ let H1 := fresh in
                 let H2 := fresh in
                 let x := fresh "x" in
                 let y := fresh "y" in
                 intros [H'1 H'2] [H1 H2] [x y]; specialize (H1 (H'1 x)); specialize (H2 (H'2 y)); generalize (conj H1 H2); clear H1 H2 H'1 H'2 x y;
                 prove_interp_related_to_eqv
               | split; prove_interp_related_to_eqv ]
          | [ |- (?A -> ?A') -> (?B -> ?B') ]
            => let H' := fresh in
               cut (B -> A);
               [ let H := fresh in
                 let x := fresh "x" in
                 intros H' H x; specialize (H (H' x)); revert H; clear H' x;
                 prove_interp_related_to_eqv
               | prove_interp_related_to_eqv ]
          | [ |- expr.interp_related_gen _ _ _ ?x /\ expr.interp_related_gen _ _ _ ?y -> ?x == ?y ]
            => let H1 := fresh in
               let H2 := fresh in
               intros [H1 H2];
               eapply expr.eqv_of_interp_related_gen; [ .. | exact H1 | exact H2 ];
               eauto
          | [ |- expr.interp_related _ _ ?x /\ expr.interp_related _ _ ?y -> ?x == ?y ]
            => let H1 := fresh in
               let H2 := fresh in
               intros [H1 H2];
               eapply expr.eqv_of_interp_related2; [ .. | exact H1 | exact H2 ];
               eauto
          | [ |- interp_related_gen _ _ _ _ ?x /\ interp_related_gen _ _ _ _ ?y -> ?x == ?y ]
            => let H1 := fresh in
               let H2 := fresh in
               intros [H1 H2];
               eapply eqv_of_interp_related_gen; [ .. | exact H1 | exact H2 ];
               eauto
          | [ |- interp_related _ _ _ ?x /\ interp_related _ _ _ ?y -> ?x == ?y ]
            => let H1 := fresh in
               let H2 := fresh in
               intros [H1 H2];
               eapply eqv_of_interp_related2; [ .. | exact H1 | exact H2 ];
               eauto
          | [ |- ?x == ?y -> exists e, expr.interp_related_gen _ _ e ?x /\ expr.interp_related_gen _ _ e ?y ]
            => erewrite expr.eqv_iff_interp_related_gen;
               [ exact (fun v => v) | eauto ]
          | [ |- ?x == ?y -> exists e, expr.interp_related _ e ?x /\ expr.interp_related _ e ?y ]
            => erewrite expr.eqv_iff_interp_related;
               [ exact (fun v => v) | eauto ]
          | [ |- ?x == ?y -> exists e, interp_related_gen _ _ _ e ?x /\ interp_related_gen _ _ _ e ?y ]
            => erewrite eqv_iff_interp_related_gen;
               [ exact (fun v => v) | eauto ]
          | [ |- ?x == ?y -> exists e, interp_related _ _ e ?x /\ interp_related _ _ e ?y ]
            => erewrite eqv_iff_interp_related;
               [ exact (fun v => v) | eauto ]
          | [ |- ?R ?x -> ?x == ?x ]
            => let H := fresh in
               intro H; generalize (conj H H); clear H;
               prove_interp_related_to_eqv
          | _ => idtac
          end.
        Local Ltac do_interp_related_to_eqv :=
          repeat match goal with
                 | [ H : ?T |- _ ]
                   => let T' := interp_related_to_eqv T DynNil in
                      assert_fails (constr_eq T T');
                      let T'' := pull_interp T' in
                      let T'' := uncurry_to_ex T'' in
                      unique assert T''
                        by (cut T'; [ clear; intros; destruct_head'_ex; eauto
                                    | revert H; prove_interp_related_to_eqv ])
                 end.

        Ltac recurse_interp_related_step :=
          let do_replace v :=
              ((tryif is_evar v then fail else idtac);
               let v' := open_constr:(_) in
               let v'' := fresh in
               cut (v = v'); [ generalize v; intros v'' ?; subst v'' | symmetry ]) in
          match goal with
          | _ => progress cbv [expr.interp_related] in *
          | _ => progress cbn [type.interp]
          | [ |- context[(fst ?x, snd ?x)] ] => progress eta_expand
          | [ |- context[match ?x with pair a b => _ end] ] => progress eta_expand
          | [ |- expr.interp_related_gen ?ident_interp ?R ?f ?v ]
            => do_replace v
          | [ |- exists (fv : ?T1 -> ?T2) (ev : ?T1),
                _ /\ _ /\ fv ev = ?x ]
            => first [ do_replace x
                     | is_evar x; do 2 eexists; repeat apply conj; [ | | reflexivity ] ]
          | _ => progress intros
          | [ |- expr.interp_related_gen _ _ _ ?ev ] => is_evar ev; eassumption
          | [ |- expr.interp_related_gen _ _ (?f @ ?x) ?ev ]
            => is_evar ev;
               let fh := fresh in
               let xh := fresh in
               set (fh := f); set (xh := x); cbn [expr.interp_related_gen]; subst fh xh;
               do 2 eexists; repeat apply conj; [ | | reflexivity ]
          | [ |- expr.interp_related_gen _ _ (expr.Abs ?f) _ ]
            => let fh := fresh in set (fh := f); cbn [expr.interp_related_gen]; subst fh
          | [ |- expr.interp_related_gen _ _ (expr.Ident ?idc) ?ev ]
            => is_evar ev;
               cbn [expr.interp_related_gen]; apply ident_interp_Proper; reflexivity
          | [ H : ?x == _ |- ?x == _ ] => exact H
          | [ |- ?x = ?y ] => tryif first [ has_evar x | has_evar y ] then fail else (progress subst)
          | [ |- ?x = ?x ] => tryif has_evar x then fail else reflexivity
          | [ |- ?ev = _ ] => is_evar ev; reflexivity
          | [ |- _ = ?ev ] => is_evar ev; reflexivity
          | [ |- ?x = ?y :> unit ] => case x; case y; reflexivity
          | [ |- ?G ] => tryif has_evar G then fail else rewrite ident.interp_ident_cons
          | [ |- ?v == ?f ?x ]
            => is_evar f; is_var x;
               tryif first [ has_evar v | has_evar x ]
               then fail
               else let f' := lazymatch (eval pattern x in v) with ?f _ => f end in
                    unify f f'
          end.

        Local Ltac do_interp_related :=
          repeat first [ progress cbv beta
                       | progress recurse_interp_related_step
                       | match goal with
                         | [ x : type.interp (base.interp base_interp) (type.base ()) |- _ ] => destruct x
                         end
                       | eassumption
                       | do 2 eexists; repeat apply conj; intros
                       | match goal with
                         | [ H : _ |- _ ] => apply H; clear H; solve [ do_interp_related ]
                         end
                       | now do_interp_related_to_eqv; cbn [type.related] in *; cbv [respectful] in *; eauto ].


        Local Hint Resolve expr.eqv_iff_ex_eqv2 expr.eqv_iff_interp_related_gen : core.
        Lemma reify_and_let_binds_base_interp_related_of_ex {t e T k T' R} {v : type.interp _ T'}
              {R_Proper : Proper (eq ==> type.related (fun t0 : base_type => eq) ==> flip impl) R}
              (HR_iff : forall v1 v2, (exists v, R v v1 /\ R v v2) <-> v1 == v2)
          : (exists kv xv,
                expr.interp_related (@ident_interp) e xv
                /\ (forall x1 x2,
                       expr.interp_related (@ident_interp) x1 x2
                       -> interp_related (@ident_interp) R (k x1) (kv x2))
                /\ kv xv == v)
            -> interp_related (@ident_interp) R (reify_and_let_binds_base_cps ident_is_var_like (t:=t) e T k) v.
        Proof using buildInterpIdentCorrect buildInvertIdentCorrect ident_interp_Proper try_make_transport_base_cps_correct.
          (** Speed up tc inference *)
          unshelve epose proof (_ : forall t, Symmetric (type.related (base_interp:=base.interp base_interp) (fun _ : base_type => eq) (t:=t))); [].
          unshelve epose proof (_ : (Proper (_ ==> type.related (fun t : base_type => eq) ==> flip impl) (interp_related ident_interp R))); [].
          cbv [expr.interp_related]; revert k v; induction t.
          all: repeat first [ progress cbn [expr.interp_related_gen interp_related reify_and_let_binds_base_cps fst snd] in *
                            | progress cbv [expr.interp_related option_rect] in *
                            | progress intros
                            | assumption
                            | progress destruct_head'_ex
                            | progress destruct_head'_and
                            | break_innermost_match_step
                            | progress expr.invert_subst
                            | solve [ eauto ]
                            | solve [ do_interp_related ]
                            | match goal with
                              | [ H : expr.interp_related_gen ?ii _ (reify_list ?ls1) ?ls2 |- _ ] => change (expr.interp_related ii (reify_list ls1) ls2) in H; rewrite expr.reify_list_interp_related_iff in H
                              | [ H : _ == ?x |- _ ] => is_var x; setoid_subst x
                              end ].
          all: match goal with
               | [ H : SubstVarLike.is_recursively_var_or_ident _ _ = _ |- _ ] => clear H
               end.
          all: lazymatch goal with
               | [ H : List.Forall2 _ ?ls1 ?ls2
                   |- interp_related _ _
                                     (list_rect ?Pv ?Nv ?Cv ?ls1 ?k)
                                     (?f ?ls2) ]
                 => let P := fresh "P" in
                    let N := fresh "N" in
                    let C := fresh "C" in
                    is_var k; is_var f; is_var ls1; is_var ls2;
                      set (P:=Pv); set (N:=Nv); set (C:=Cv);
                        generalize dependent f; intro f; generalize dependent k; intro k; revert f k;
                          induction H; cbn [list_rect]; intros
               end.
          all: repeat match goal with
                      | [ F := ?f |- _ ]
                        => match goal with
                           | [ |- context G[F ?x] ]
                             => let G' := context G[f x] in
                                change G'; cbv beta
                           end
                      | [ H : forall x1 x2, ?R x1 x2 -> ?R' (?f1 x1) (?f2 x2) |- ?R' (?f1 _) (?f2 _) ]
                        => apply H; clear H
                      | [ |- expr.interp_related_gen _ _ _ nil ] => reflexivity
                      | [ H : _ |- interp_related _ _ (reify_and_let_binds_base_cps _ _ _ _) _ ] => apply H
                      | [ |- exists kv xv, _ /\ _ /\ kv xv == ?f (?x :: ?xs) ]
                        => exists (fun x' => f (x' :: xs)), x; repeat apply conj; [ | | reflexivity || now do_interp_related ]
                      | _ => assumption
                      | _ => progress intros
                      | [ IH : (forall k k', _ -> ?R (list_rect ?P ?N ?C ?ls1 k') (k ?ls2))
                          |- ?R (list_rect ?P ?N ?C ?ls1 ?k'v) ?RHS ]
                        => let kv := match (eval pattern ls2 in RHS) with ?kv _ => kv end in
                           apply (IH kv k'v); clear IH
                      | _ => solve [ do_interp_related ]
                      end.
        Qed.

        Local Hint Resolve expr.eqv_iff_interp_related : core.
        Lemma reify_and_let_binds_base_interp_related {t e v}
          : expr.interp_related (@ident_interp) e v
            -> interp_related (@ident_interp) (expr.interp_related (@ident_interp)) (reify_and_let_binds_base_cps ident_is_var_like (t:=t) e _ Base) v.
        Proof using buildInterpIdentCorrect buildInvertIdentCorrect ident_interp_Proper try_make_transport_base_cps_correct.
          intro; eapply reify_and_let_binds_base_interp_related_of_ex; eauto.
          eexists id, v; repeat split; eauto.
        Qed.

        Lemma Interp_LetBindReturn {t} (e : expr.Expr t) (Hwf : expr.Wf e) : expr.Interp ident_interp (LetBindReturn ident_is_var_like e) == expr.Interp ident_interp e.
        Proof using buildInvertIdentCorrect ident_interp_Proper try_make_transport_base_cps_correct.
          apply interp_let_bind_return with (G:=nil); cbn [List.In]; eauto; tauto.
        Qed.
      End with_interp.

      Lemma Wf_LetBindReturn {t} (e : expr.Expr t) (Hwf : expr.Wf e) : expr.Wf (LetBindReturn ident_is_var_like e).
      Proof. intros ??; apply wf_let_bind_return, Hwf. Qed.
    End reify.
  End UnderLets.

  #[global] Hint Resolve UnderLets.Wf_LetBindReturn : wf.
  #[global] Hint Opaque UnderLets.LetBindReturn : wf interp rewrite.
  #[global] Hint Rewrite @UnderLets.Interp_LetBindReturn : interp.
End Compilers.

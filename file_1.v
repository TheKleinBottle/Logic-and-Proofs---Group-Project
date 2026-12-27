Require Import ssreflect ssrbool.
From Stdlib Require Import List.
From Stdlib Require Import Bool.Bool.

(* propositional formulas *)
Inductive PROP :=
  | PVAR : nat -> PROP
  | POR : PROP -> PROP -> PROP
  | PAND  : PROP -> PROP -> PROP
  | PIMP  : PROP -> PROP -> PROP
  | PBOT : PROP.


(* truth values for PROP formulas *)
Fixpoint pval (I : nat -> bool) p :=
  match p with
  | PBOT => false
  | PVAR n => I n
  | POR A B => (pval I A) || (pval I B)
  | PAND A B => (pval I A) && (pval I B)
  | PIMP A B => if (pval I A) then (pval I B) else true
  end.

Definition PNOT A := PIMP A PBOT.

(* provabilty for PROP formulas *)

Inductive pnd : list PROP -> PROP -> Prop :=
| PAx : forall G p, In p G -> pnd G p
| Por1 : forall G A B, pnd G A -> pnd G (POR A B)
| Por2 :  forall G A B, pnd G B -> pnd G (POR A B)
| Pore : forall G A B C,
    pnd G (POR A B) ->
    pnd (A::G) C -> pnd (B::G) C -> pnd G C
| Pandi : forall G A B, pnd G A -> pnd G B -> pnd G (PAND A B)
| Pande1 :  forall G A B,  pnd G (PAND A B) -> pnd G A
| Pande2 :  forall G A B,  pnd G (PAND A B)-> pnd G B
| Pimpi : forall G A B, pnd (A::G) B -> pnd G (PIMP A B)
| Pimpe : forall G A B, pnd G A -> pnd G (PIMP A B) ->
                                       pnd G B
| PEM : forall G A, pnd G (POR A (PNOT A))
| PFe : forall G A, pnd G PBOT -> pnd G A
| PWk : forall G A B, pnd G A -> pnd (B::G) A.


(* Soudness : a derivable formula has the value true *)
Definition psuits I G :=
  forall p, In p G -> pval I p = true.

Lemma psound : forall G p, pnd G p ->
                           forall I, psuits I G -> pval I p = true.
Proof. 
move => G p H.
induction H; move => I.
- move => p0.
  exact (p0 p H).
- move => H2.
  simpl.
  apply Bool.orb_true_iff.
  left.
  exact (IHpnd I H2).
- move => H2.
  simpl.
  apply Bool.orb_true_iff.
  right.
  exact (IHpnd I H2).
- move => H2.
  assert (Hpor : pval I (POR A B) = true).
  apply IHpnd1.
  exact H2.
  simpl in Hpor.
  apply Bool.orb_true_iff in Hpor.
  destruct Hpor as [HA | HB].
  apply IHpnd2.
  unfold psuits.
  move => p Hp.
  simpl in Hp.
  destruct Hp as [Hp | Hp].
  rewrite <- Hp.
  exact HA.
  unfold psuits in H2.
  exact (H2 p Hp).
  apply IHpnd3.
  unfold psuits.
  move => p Hp.
  simpl in Hp.
  destruct Hp as [Hp | Hp].
  rewrite <- Hp.
  apply HB.
  unfold psuits in H2.
  exact (H2 p Hp).
- move => H2.
  simpl.
  apply Bool.andb_true_iff.
  split.
  exact (IHpnd1 I H2).
  exact (IHpnd2 I H2).
- move => H2.
  assert (Hconj: pval I (PAND A B) = true).
  exact (IHpnd I H2).
  simpl in Hconj.
  apply Bool.andb_true_iff in Hconj.
  destruct Hconj as [HA HB].
  exact HA.
- move => H2.
  assert (Hconj: pval I (PAND A B) = true).
  exact (IHpnd I H2).
  simpl in Hconj.
  apply Bool.andb_true_iff in Hconj.
  destruct Hconj as [HA HB].
  exact HB.
- move => H2.
  simpl.
  destruct (pval I A) eqn:HA.
  apply IHpnd.
  unfold psuits.
  move => p Hp.
  destruct Hp as [Hp | Hp].
  rewrite <- Hp.
  exact HA.
  unfold psuits in H2.
  exact (H2 p Hp).
  reflexivity.
- move => H2.
  assert (Himp: pval I (PIMP A B) = true).
  exact (IHpnd2 I H2).
  simpl in Himp.
  destruct (pval I A) eqn:HA.
  exact Himp.
  assert (pval I A = true).
  exact (IHpnd1 I H2).
  rewrite H1 in HA.
  discriminate HA.
- move => H2.
  simpl.
  apply Bool.orb_true_iff.
  destruct (pval I A) eqn:HA.
  left.
  reflexivity.
  right.
  reflexivity.
- move => H2.
  destruct (pval I A) eqn:HA.
  reflexivity.
  apply IHpnd in H2.
  simpl in H2.
  exact H2.
- unfold psuits.
  move => p.
  apply IHpnd.
  unfold psuits.
  move => C HC.
  assert (In C (B :: G)).
  simpl.
  right.
  exact HC.
  exact (p C H0).
Qed.

(* If-then-else formulas *)
Inductive prop :=
  VAR : nat -> prop
| IMP : prop -> prop -> prop
| BOT : prop.

Definition NOT p := (IMP p BOT).

(* logical rules for IFE formulas *)
Inductive nd : list prop -> prop -> Prop :=
  Fe : forall G p, nd G BOT -> nd G p
| Ax : forall G p, In p G -> nd G p
| Ii : forall G p q, nd (p::G) q -> nd G (IMP p q)
| Ie : forall G p q, nd G p -> nd G (IMP p q) -> nd G q
| Cl : forall G p, nd G (IMP (IMP (IMP p BOT) BOT) p).

(* One structural lemma: any context containing G will do.
   It covers weakening, exchange and contraction at once. *)
   
(* says that L subset L' then a::L subset a::L' *)
Lemma incl_cc : forall (A : Type) (a : A) l l',
                     incl l l' -> incl (a::l) (a::l').
Proof. by move => T a l l' h x [<-|hx]; [left | right; apply h]. Qed.

Lemma nd_incl : forall G p, nd G p -> forall G', incl G G' -> nd G' p.
Proof.
  move => G p H.
  induction H; move => G' h.
  - apply Fe.
    apply IHnd.
    exact h.
  - apply Ax.
    apply  h.
    exact H.
  - apply Ii.
    assert (incl (p::G) (p :: G')).
    apply incl_cc.
    exact h.
    apply IHnd.
    exact H0.
  - apply (Ie G' p q).
    apply IHnd1.
    exact h.
    apply IHnd2.
    exact h.
  - apply Cl.
Qed.

(* Discharges the inclusion goals we meet below *)
Ltac incl_tac := let x := fresh in move => x /=; rewrite ?in_app_iff /=; tauto.

Lemma weak : forall G1 G2 A p,
    nd (G1++G2) p -> nd (G1++A::G2) p.
Proof.
  move => G1 G2 A p H.
  assert (incl (G1 ++ G2) (G1 ++ A :: G2)).
  incl_tac.
  apply (nd_incl (G1 ++ G2) p H (G1 ++ A::G2)).
  exact H0.
Qed.

Lemma weak_cons : forall A G p,
    nd G p -> nd (A::G) p.
Proof.
  move => A G p H.
  assert (incl (G) (A::G)).
  incl_tac.
  apply (nd_incl G p H (A :: G) H0).
Qed.


(* truth values for IFE formulas *)
Fixpoint val (I : nat -> bool) p :=
  match p with
  | BOT => false
  | VAR n => I n
  | IMP p q => match (val I p), (val I q) with
               | true, false => false
               | _, _ => true
               end
  end.


(* soundness for IFE formulas *)
Definition suits I G :=
  forall p, In p G -> val I p = true.

(* This proof is a little longer than the following ones
you may admit it before doing the next lemmas *)
Lemma sound : forall G p, nd G p -> forall I, suits I G -> val I p = true.
Proof.

  move => G0 p0 ndgp I suitsig.
  induction ndgp.
  - assert (val I BOT = true). 
      exact (IHndgp suitsig).
    discriminate.
  - apply suitsig.
    exact H.
  - simpl.
    case E0: (val I p); try done.
    case E1: (val I q); try done.
    assert (suits I (p :: G)).
      move => p0 inp0g.
      elim inp0g.
      * move => pp0.
        rewrite <- pp0.
        exact E0.
      * move => inp0.
        apply suitsig.
        exact inp0.
      * assert (val I q = true).
          exact (IHndgp H).
        rw E1 in H0.
        discriminate.
  - assert (val I p = true).
      exact (IHndgp1 suitsig).
    assert (val I (IMP p q) = true).
      exact (IHndgp2 suitsig).
    simpl in H0.
    rw H in H0.
    elim H0.
    case E: (val I q); try done.
  - simpl.
    case E: (val I p); try done.

Qed.    

(* translating PROP to IFE formulas *)
Fixpoint trad (P:PROP) :=
  match P with
  | PBOT => BOT
  | PVAR n => VAR n
  | PIMP A B => IMP (trad A)(trad B)
  | PAND A B => BOT (* FIX ME !!! *)
  | POR A B => BOT (* FIX ME !!! *)
  end.

(* We also translate contexts *)
Definition ltrad := (map trad).

(* Truth values commute with translations *)
Lemma com1 : forall A I,
    pval I A = val I (trad A).
Admitted.


(* Translation commutes with provability *)
Lemma pnd_nd :  forall G A, pnd G A -> nd (ltrad G) (trad A).
induction 1; simpl.
Admitted.




(* Back-translation prop -> PROP *)
Fixpoint dart (P:prop) :=
  match P with
  | VAR n => PVAR n
  | IMP A B => PIMP (dart A)(dart B)
  | BOT => PBOT
  end.

Definition ldart := map dart.


Lemma pnd_dne : forall G A, pnd G (PNOT (PNOT A)) -> pnd G A.
Proof.
Admitted.

Lemma DN : forall G A, pnd G (PIMP (PNOT (PNOT A)) A).
Proof.
Admitted.

Lemma nd_pnd : forall G A, nd G A -> pnd (ldart G)(dart A).
Admitted.

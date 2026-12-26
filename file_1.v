Require Import ssreflect ssrbool.
Require Import List.
Require Import Bool.Bool.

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
induction H; move => I ps.
- apply (ps p H).
- simpl.
  apply orb_true_iff.
  left.
  apply (IHpnd I ps).
- simpl.
  apply orb_true_iff.
  right.
  apply (IHpnd I ps).
- simpl in IHpnd1.
  assert(pval I A || pval I B = true).
    apply (IHpnd1 I ps).
  apply orb_true_iff in H2.
  case H2.
  + move => hyp.
    apply IHpnd2.
    unfold psuits.
    move => p0. 
    move => test.
    elim test.
    move => eqa.
    rewrite <- eqa.
    exact hyp.
    move => inp0. 
    apply ps.
    exact inp0.
  + move => pvalib.
    apply IHpnd3.
    unfold psuits.
    move => p0 test.
    elim test.
    move => bp0.
    rewrite <- bp0.
    exact pvalib.
    move => inp0.
    apply ps.
    exact inp0.
- simpl.
  apply andb_true_iff.
  split.
  + apply (IHpnd1 I ps).
  + apply (IHpnd2 I ps).
- assert (pval I (PAND A B) = true).
  exact (IHpnd I ps).
  simpl in H0.
  apply andb_true_iff in H0.
  destruct H0.
  exact H0.
- assert (pval I (PAND A B) = true).
  exact (IHpnd I ps).
  simpl in H0.
  apply andb_true_iff in H0.
  destruct H0.
  exact H1.
- simpl.
  elim E: (pval I A).
  apply (IHpnd I).
  unfold psuits.
  move => p0.
  simpl.
  move => inp0g.
  elim inp0g.
  move => Ap0.
  rewrite <- Ap0.
  exact E.
  apply ps.
  trivial.
- simpl in IHpnd2.
  assert (pval I A = true).
    apply(IHpnd1 I ps).
  assert ((if pval I A then pval I B else true) = true).
    apply (IHpnd2 I ps).
  rw H1 in H2.
  exact H2.
- simpl.
  case E: (pval I A).
  trivial.
  trivial.
- simpl in IHpnd.
  assert (false = true).
    exact (IHpnd I ps).
  discriminate.
- simpl in IHpnd.
  apply IHpnd.
  unfold psuits in ps.
  unfold psuits.
  move => p0 inp0g.
  simpl in ps.
  assert (B = p0 \/ In p0 G -> pval I p0 = true).
    exact (ps p0).
  apply H0.
  right.
  exact inp0g.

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
Lemma incl_cc : forall (A : Type) (a : A) l l',
                     incl l l' -> incl (a::l) (a::l').
Proof. by move => T a l l' h x [<-|hx]; [left | right; apply h]. Qed.

Lemma nd_incl : forall G p, nd G p -> forall G', incl G G' -> nd G' p.
Proof.

  move => G0 p0 ndgp G1 inclgg.
  induction ndgp.
  - apply Fe.
    exact (IHndgp inclgg).
  - apply Ax.
    unfold incl in inclgg.
    apply (inclgg p H).
  - apply Ii.
     


  

  


  

(* Discharges the inclusion goals we meet below *)
Ltac incl_tac := let x := fresh in move => x /=; rewrite ?in_app_iff /=; tauto.

Lemma weak : forall G1 G2 A p,
    nd (G1++G2) p -> nd (G1++A::G2) p.
Proof.
Admitted.

Lemma weak_cons : forall A G p,
    nd G p -> nd (A::G) p.
Proof.
Admitted.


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
Admitted.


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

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
(*
Explained
PVAr is for propositional variables so it takes in a nat (which is its nulber) and returns a proposition
POR is logical OR
PAND is logical AND
PIMP is logical implication
All three above therefor take in 2 prop to produce a new one with the corresponding truth table used
PBOT is for false
*)

(* truth values for PROP formulas *)
Fixpoint pval (I : nat -> bool) p :=
  match p with
  | PBOT => false
  | PVAR n => I n
  | POR A B => (pval I A) || (pval I B)
  | PAND A B => (pval I A) && (pval I B)
  | PIMP A B => if (pval I A) then (pval I B) else true
  end.
(*
Explained
pval is a function that gives to a prop p it's value
The I stands for the valuation we give.
This is why PVAR depends on I
Note that the I is also passed through recursively just because the valuation needs to be explicit (and the same)
*)

Definition PNOT A := PIMP A PBOT.
(*
Explained
This is just to declare the PNOT which is the not proposition
This says that not A is A => False
*)

(*
Additional comments
We do not add PTOP (true) and PNOT directly in PROP
This is to simpliy proofs since they are not actually necessary so it avoids extra cases
*)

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
(*
Explained
pnd stands for propositional natural deduction so it's just defining the logic system
It takes as input a context (list Prop) and 

These are all explained in the LEC6 eexplained pdf
P is for proposition
or / and / imp are name of the operation
e / i stand for what type of operation it is
1 / 2 are for the variant of said poperation

PEM is for Excluded middle
PFe is for absurdity 
PWk is for weakening, note that :: is the cons operator which prepends

To rw each, it can be seen as before the  -> is what is above the line and after is under for the usual logic writting

We also notive that the base cases are either axioms or LEM 
The recursive cases are everything else
*)


(* Soudness : a derivable formula has the value true *)
Definition psuits I G :=
  forall p, In p G -> pval I p = true.
(*
Explained
Given a valuation I and a context G
We say that I suits G if :
Any proposition in the context gets evaluated to true for that valuation
Its I \in [[G]] in the LEC6 explainer notation
*)

Lemma psound : forall G p, pnd G p ->
                           forall I, psuits I G -> pval I p = true.
Proof. 
move => G p H.
induction H; move => I.
- unfold psuits.
  move => p0.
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
  rewrite <-Hp.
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
  rw H1 in HA.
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
(*
Explained
This is the proof for the soundness of our logical system
For a given context and proposition, if there is a way to prove it by building a logic tree
Then it must be true that for any suitable valuation
The value of the proposition given that valuation evaluates to true

Proof technique used is an induction on the pnd
This is will create 12 subgoals that represent each situation we might be in
1 is axiom so it is quite straight forward
2 / 3 are or introduction so we just break the POR into \/
4 is the annoying one 
  We first assert that POR A B is true for a given valuation 
  We then do a case analysis with destruct
5 Is just a split since we have and
6 / 7 is done by destructing the and wihch is done by first asserting that it is true
8 / 9 is done with simply destructing the if and doing the case analysis
10 is done by doing a case analysis on the pval I A
11 is done also by case analysis but with the second case leading to a contradiction
   note that we used exact but discriminate might be a bit more intuitive
12 We use the assert to break down the conditions

Note that usually, a proof involving a pnd induction will all look like this
The mathods used in the later proofs will not be explained again
*)

(* If-then-else formulas *)
Inductive prop :=
  VAR : nat -> prop
| IMP : prop -> prop -> prop
| BOT : prop.
(*
Explained
This is the definition of the ifform
VAR is the propositional variable (equivalent to PVAR)
BOT is the equivalent to PBOT
IMP is implication equivalent to PIMP

Notice AND OR missing but that is because we can construct them with the IMP
*)

Definition NOT p := (IMP p BOT).

(* logical rules for IFE formulas *)
Inductive nd : list prop -> prop -> Prop :=
  Fe : forall G p, nd G BOT -> nd G p
| Ax : forall G p, In p G -> nd G p
| Ii : forall G p q, nd (p::G) q -> nd G (IMP p q)
| Ie : forall G p q, nd G p -> nd G (IMP p q) -> nd G q
| Cl : forall G p, nd G (IMP (IMP (IMP p BOT) BOT) p).
(*
Explained
This is the equivalent to pnd of IFE
Fe is ex-falso
Ax is axiom
Ii is implication introduction
Ie is implication elimination
Cl is double negation which is equivalent to LEM
*)

(* One structural lemma: any context containing G will do.
   It covers weakening, exchange and contraction at once. *)
   
(* says that L subset L' then a::L subset a::L' *)
Lemma incl_cc : forall (A : Type) (a : A) l l',
                     incl l l' -> incl (a::l) (a::l').
Proof. by move => T a l l' h x [<-|hx]; [left | right; apply h]. Qed.

Lemma nd_incl : forall G p, nd G p -> forall G', incl G G' -> nd G' p.
Proof.
  move => G p H.
  induction H.
  - move => G' h.
    apply Fe.
    apply IHnd.
    exact h.
  - move => G' h.
    apply Ax.
    apply  h.
    exact H.
  - move => G' h.
    apply Ii.
    assert (incl (p::G) (p :: G')).
    apply incl_cc.
    exact h.
    apply IHnd.
    exact H0.
  - move => G' H1.
    apply (Ie G' p q).
    apply IHnd1.
    exact H1.
    apply IHnd2.
    exact H1.
  - move => G' H1.
    apply Cl.
Qed.

(*
Note
incl just means that the first argument's elements are all in the second
*)

(* Discharges the inclusion goals we meet below *)
Ltac incl_tac := let x := fresh in move => x /=; rw ?in_app_iff /=; tauto.

Lemma weak : forall G1 G2 A p,
    nd (G1++G2) p -> nd (G1++A::G2) p.
Proof.
  move => G1 G2 A p H.
  assert (incl (G1 ++ G2) (G1 ++ A :: G2)).
  incl_tac.
  apply (nd_incl (G1 ++ G2) p H (G1 ++ A::G2)).
  exact H0.
Qed.

(*
Note
++ is list concatenation
*)

Lemma weak_cons : forall A G p,
    nd G p -> nd (A::G) p.
Proof.
  move => A G p H.
  assert (incl (G) (A::G)).
  incl_tac.
  apply (nd_incl G p H (A :: G) H0).
Qed.

(*
This is PWk for nd
Again, this is left out so that a recursion on nd has less cases
*)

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
(*
Explained
This is just the IFE equivalent of pval
It is also noticeably shorter
*)

(* soundness for IFE formulas *)
Definition suits I G :=
  forall p, In p G -> val I p = true.

(* This proof is a little longer than the following ones
you may admit it before doing the next lemmas *)
Lemma sound : forall G p, nd G p -> forall I, suits I G -> val I p = true.
Proof.
move => G p.
move => H.
induction H; move => I h.
- assert (val I BOT = true).
  exact (IHnd I h).
  simpl in H0.
  discriminate.
- unfold suits in h.
  exact (h p H).
- simpl.
  destruct (val I p) eqn:Hp.
  destruct (val I q) eqn:Hq.
  reflexivity.
  assert (val I q = true).
  apply IHnd.
  unfold suits.
  move => r Hr.
  unfold suits in h.
  simpl in Hr.
  destruct Hr as [Heq | Hin].
  symmetry in Heq.
  rw Heq.
  exact Hp.
  exact (h r Hin).
  rw Hq in H0.
  exact H0.
  reflexivity.
- simpl in IHnd2.
  destruct (val I p) eqn:Hp.
  destruct (val I q) eqn:Hq.
  reflexivity.
  assert ((if val I p then if val I q then true else false else true) = true).
  apply IHnd2.
  exact h.
  rw Hp Hq in H1.
  exact H1.
  assert (val I p = true).
  apply IHnd1.
  exact h.
  rw Hp in H1.
  discriminate.
- simpl.
  destruct (val I p) eqn:Hp.
  reflexivity.
  reflexivity.
Qed.
(*
Explained
Again this is just psound but for IFE
We induct on the 5 cases

1  This is usual contradiction  
2  straightforward
3  We simply distruct the nested vals and do a case analysis
   This gives us either a trivial statement of a contradiction
4  Similar to 4 but we destruct in the hypothesis
5  Case analysis

Again as it is with pnd, nd induction will often look similar
*)

(* translating PROP to IFE formulas *)
Fixpoint trad (P:PROP) :=
  match P with
  | PBOT => BOT
  | PVAR n => VAR n
  | PIMP A B => IMP (trad A)(trad B)
  | PAND A B => NOT (IMP (trad A) (NOT (trad B)))
  | POR A B => IMP (NOT (trad A)) (trad B)
  end.
(*
Explained
This is the function that takes a proposition and turns it into an IFE
This is what we have to show stays consitent with valuation in order to prove completeness
Proving completeness of IFE would then show comepleteness of PORP
*)

(* We also translate contexts *)
Definition ltrad := (map trad).

(* Truth values commute with translations *)
Lemma com1 : forall A I,
    pval I A = val I (trad A).
Proof.
    move => A I.
    induction A; simpl; 
    try reflexivity; 
    rewrite <- IHA1; 
    rewrite <- IHA2;
    destruct (pval I A1) eqn:HA1;
    destruct (pval I A2) eqn:HA2;
    reflexivity.
Qed.
(*
The original proof was
    move => A I.
    induction A.
    - simpl. reflexivity.
    - simpl.
      rewrite <- IHA1.
      rewrite <- IHA2.
      destruct (pval I A1) eqn:HA1.
      destruct (pval I A2) eqn:HA2.
      reflexivity.
      reflexivity.
      simpl.
      destruct (pval I A2) eqn:HA2.
      reflexivity.
      reflexivity.
    - simpl.
      rewrite <- IHA1.
      rewrite <- IHA2.
      destruct (pval I A1) eqn:HA1.
      destruct (pval I A2) eqn:HA2.
      trivial.
      trivial.
      trivial.
    - simpl.
      rewrite <- IHA1.
      rewrite <- IHA2.
      destruct (pval I A1) eqn:HA1.
      destruct (pval I A2) eqn:HA2.
      trivial.
      trivial.
      trivial.
    - simpl.
      trivial.
*)

(*
Explained
This shows that truth is preserved under traduction from PROP to IFE and other way around

nd induction
For each case we find that destructing as far as possible gives rise to simple equalities

*)


Lemma trad_map_remove : forall G p,
    In p G -> In (trad p) (map trad G).
Proof.
    induction G.
    - done.
    - move => p H.
      simpl in H.
      simpl.
      destruct H as [H1 | H2].
      left.
      rw H1.
      reflexivity.
      right.
      exact (IHG p H2).
Qed.
(*
This is just a helper function used in pnd_nd
*)

(* Translation commutes with provability *)
Lemma pnd_nd :  forall G A, pnd G A -> nd (ltrad G) (trad A).
Proof.
induction 1; simpl.
- unfold ltrad.
  apply Ax.
  apply trad_map_remove.
  done.
- apply Ii.
  apply Fe.
  unfold NOT.
  apply Ie with (p := trad A).
  apply (nd_incl (ltrad G) (trad A)).
  exact IHpnd.
  incl_tac.
  apply Ax.
  simpl. 
  left.
  reflexivity.
- apply Ii.
  apply weak_cons.
  exact IHpnd.
- apply (Ie (ltrad G) (NOT (NOT (trad C))) (trad C)).
  apply Ii.
  unfold NOT.
  assert (HA : nd (NOT (trad C) :: ltrad G) (NOT (trad A))).
  apply Ii.
  unfold NOT.
  apply (Ie (trad A :: NOT (trad C) :: ltrad G) (trad C) BOT).
  apply (nd_incl (trad A :: ltrad G) (trad C)).
  exact IHpnd2.
  incl_tac.
  apply Ax.
  simpl.
  right.
  left.
  reflexivity.
  assert (HB : nd (NOT (trad C) :: ltrad G) (trad B)).
  apply (Ie (NOT (trad C) :: ltrad G) (NOT (trad A)) (trad B)).
  exact HA.
  apply (nd_incl (ltrad G) (IMP (NOT (trad A)) (trad B))).
  exact IHpnd1.
  incl_tac.
  apply (Ie (IMP (trad C) BOT :: ltrad G) (trad B) BOT).
  apply (nd_incl (NOT (trad C) :: ltrad G)(trad B)).
  exact HB.
  incl_tac.
  apply Ii.
  apply (Ie (trad B :: IMP (trad C) BOT :: ltrad G) (trad C) BOT).
  apply (nd_incl (trad B :: ltrad G) (trad C)).
  exact IHpnd3.
  incl_tac.
  apply Ax.
  simpl.
  right.
  left.
  reflexivity.
  apply Cl.
- apply Ii.
  apply (Ie (IMP (trad A) (NOT (trad B)) :: ltrad G)
            (trad B) BOT).
  apply (nd_incl (ltrad G) (trad B)).
  exact IHpnd2.
  incl_tac.
  apply Ii.
  apply (Ie (trad B :: IMP (trad A) (NOT (trad B)) :: ltrad G)
            (trad B) BOT).
  apply Ax.
  simpl. 
  left. 
  reflexivity.
  apply (Ie (trad B :: IMP (trad A) (NOT (trad B)) :: ltrad G)
            (trad A) (NOT (trad B))).
  apply (nd_incl (ltrad G) (trad A)).
  exact IHpnd1.
  incl_tac.
  apply Ax.
  simpl. 
  right. 
  left. 
  reflexivity.
 - apply (Ie (ltrad G) (NOT (NOT (trad A))) (trad A)).
  apply Ii.
  simpl in IHpnd.
  apply (Ie (NOT (trad A) :: ltrad G)(IMP (trad A) (NOT (trad B))) BOT).
  apply Ii.
  apply Fe.
  apply (Ie (trad A :: NOT (trad A) :: ltrad G) (trad A) BOT).
  apply Ax.
  simpl. 
  left. 
  reflexivity.
  apply Ax.
  simpl. 
  right. 
  left. 
  reflexivity.
  apply (nd_incl (ltrad G) (NOT (IMP (trad A) (NOT (trad B))))).
  exact IHpnd.
  incl_tac.
  apply Cl.
- apply (Ie (ltrad G) (NOT (NOT (trad B))) (trad B)).
  apply Ii.
  apply (Ie (NOT (trad B) :: ltrad G) (IMP (trad A) (NOT (trad B))) BOT).
  apply Ii.
  apply Ax.
  simpl. right. left. reflexivity.
  apply (nd_incl (ltrad G)(NOT (IMP (trad A) (NOT (trad B))))).
  exact IHpnd.
  incl_tac.
  apply Cl.
- apply Ii.
  exact IHpnd.
- apply (Ie (ltrad G) (trad A) (trad B)).
  exact IHpnd1.
  exact IHpnd2.
- apply Ii.
  apply Ii.
  apply (Ie (trad A :: NOT (trad A) :: ltrad G)(trad A) BOT).
  apply Ax.
  simpl.
  left.
  reflexivity.
  apply Ax.
  simpl.
  right.
  left.
  reflexivity.
- apply Fe.
  simpl in IHpnd.
  exact IHpnd.
- apply weak_cons.
  exact IHpnd.
Qed.
(*
Explained
This is the lemma that says that if we can prove something in pnd then we can
prove its translation in nd.
We induct on the pnd derivation which gives 12 subgoals, one for each pnd rule.

1  Ax: straightforward.
2  Por1: constructive introduction of the encoded disjunction, from A we get
   NOT A implies B by contradiction.
3  Por2: same idea as Por1 but we just weaken B into the bigger context.
4  Pore: the hard case. nd has no case split so we simulate the classical case
   split on A using NOT NOT C and Cl. We assume NOT C, derive NOT A from
   A proves C, derive B from NOT A implies B, derive C from B proves C, and
   contradict NOT C. Then Cl gives C.
5  Pandi: constructive introduction of the encoded conjunction.
6  Pande1: classical extraction of A from the encoded conjunction using Cl.
7  Pande2: same idea as Pande1 but for B.
8  Pimpi: direct translation to Ii.
9  Pimpe: direct translation to Ie.
10 PEM: the translated excluded middle is NOT A implies NOT A, which is trivial.
11 PFe: direct translation to Fe.
12 PWk: direct translation to weak_cons.
*)


(* Back-translation prop -> PROP *)
Fixpoint dart (P:prop) :=
  match P with
  | VAR n => PVAR n
  | IMP A B => PIMP (dart A)(dart B)
  | BOT => PBOT
  end.
(*
Explained
trad but in the opposite direction (IFE to PROP)
why name it like that?? help
*)

Definition ldart := map dart.


Lemma pnd_dne : forall G A, pnd G (PNOT (PNOT A)) -> pnd G A.
Proof.
move => G A H.
apply (Pore G A (PNOT A) A).
apply PEM.
apply PAx.
simpl.
left.
reflexivity.
apply PFe with (A := A).
apply (Pimpe (PNOT A :: G) (PNOT A) (PBOT)).
apply PAx.
simpl.
left.
reflexivity.
apply PWk.
exact H.
Qed.
(*
Explained
Here we are just proving that double negation is true in pnd
This only works since we are already admitting EM as of of the operation we can do.

The proof is done so that we do the OR exclusion
Then we have multiple cases, 
one of them is solved with the LEM
one is solved with Axiom (when we assume A)
last one is solved by contradiction (when we assule not A)
*)

Lemma dart_map_remove: forall G p, In p G -> In (dart p) (ldart G).
Proof.
  move => G p.
  induction G.
  trivial.
  simpl.
  move => assump.
  case assump.
  * move => ap.
    left.
    rw ap.
    reflexivity.
  * move => H.
    right.
    apply (IHG H).
(*
Explained
dart version of trad equivalent
*)

Qed.
Lemma nd_pnd : forall G A, nd G A -> pnd (ldart G)(dart A).
Proof.
move => G A H.
induction H.
- simpl in IHnd.
  apply PFe.
  exact IHnd.
- apply PAx.
  apply dart_map_remove.
  exact H.
- apply Pimpi.  
  exact IHnd.
- apply (Pimpe (ldart G) (dart p) (dart q)).
  exact IHnd1.
  exact IHnd2.
- change (pnd (ldart G) (PIMP (PNOT (PNOT (dart p))) (dart p))).
  apply Pimpi.
  apply pnd_dne.
  apply PAx.
  simpl.
  left.
  reflexivity.
Qed.

(*
Explained
This is the final piece of the puzzle
since we proved pnd_nd, proving nd_pnd will mean these logic systems are equivalent
Since they are equivalent (and have com1), if we show completeness of nd then
We will have shown completeness of pnd.
I'm guessing this will be the next notebook.

So let's prove nd_pnd
Similarly to pnd_nd we induct on nd
1 Fe: directly PFe with the induction hypothesis.
2 Ax: dart_map_remove then PAx.
3 Ii: directly Pimpi.
4 Ie: directly Pimpe with the two induction hypotheses.
5 Cl: its translation is exactly the double negation formula that pnd_dne proves.
*)












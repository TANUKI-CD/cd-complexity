module

public import OctonionRank.RankTwenty.OpenTransform

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]


open Filter
variable {X Y I J ι κ τ : Type*} [DecidableEq ι] [DecidableEq κ]
  {B : Cone F (Degrees ι) X σ} {C : Cone F (Degrees κ) Y τ}
  {P Q : System B E} {R U : System C V}
  {S : Set X} {H : Set Y} {K : Degrees ι ≃+ Degrees κ}
  {f : I → X} {j : J → Y} {k : J ≃ I}
  {g : Degrees ι} {d : Degrees κ} {u : X → E} {v : Y → V}

def openTransfer (hb : B.Complete) (hc : C.Complete)
    (o : OpenPart B (B.along f) f) (p : OpenPart C (C.along j) j)
    (h : Charted B C f j k K) (r : Charted C B j f k.symm K.symm)
    (i : Identifies k K (P.induce f) (Q.induce f) (R.induce j) (U.induce j)) :
    Transfer (h.chart hb p) (r.chart hc o) P Q R U where
  op := extended f j k i.go
  main := by
    intro a u
    apply p.close
    funext y
    rw [Function.comp_apply,Function.comp_apply,extended_eval p]
    change i.go y (B.coord a (f (k y)) • u _) =
      (h.chart hb p).coords a (j y) • extended f j k i.go u (j y)
    rw [extended_eval p,h.eval,map_smul]
  other := by
    intro a u
    apply p.close
    funext y
    rw [Function.comp_apply,Function.comp_apply,extended_eval p]
    change i.go y ((r.chart hc o).coords a (f (k y)) • u _) =
      C.coord a (j y) • extended f j k i.go u (j y)
    rw [extended_eval p,r.eval,k.symm_apply_apply,map_smul]
  maps _ _ := extended_maps o p i
  lower _ _ := extended_lower o p i
  lift _ _ := extended_lift o p i

variable [Finite σ] [Finite τ] [Finite ι] [Finite κ] [IsAlgClosed F]

theorem open_delta (hb : B.Complete) (hc : C.Complete)
    (o : OpenPart B (B.along f) f) (p : OpenPart C (C.along j) j)
    (h : Charted B C f j k K) (r : Charted C B j f k.symm K.symm)
    (a : Presented P Q (Set.range f)) (b : Presented R U (Set.range j))
    (i : Identifies k K (P.induce f) (Q.induce f) (R.induce j) (U.induce j)) :
    P.delta Q = subst K.toAddMonoidHom (R.delta U) :=
  (openTransfer hb hc o p h r i).delta hb hc a.top a.bot a.le a.supp b.top b.bot b.le b.supp

set_option maxHeartbeats 55000 in
theorem region_delta (hb : B.Complete) (hc : C.Complete)
    (hs : (B.sectionAtSet S).Complete) (hh : (C.sectionAtSet H).Complete)
    (o : Region B S f) (p : Region C H j)
    (h : Charted B C f j k K) (r : Charted C B j f k.symm K.symm)
    (a : Presented P Q (Set.range f)) (b : Presented R U (Set.range j))
    (ha : P.Confined S) (hr : R.Confined H)
    (i : Identifies k K (P.induce f) (Q.induce f) (R.induce j) (U.induce j)) :
    P.delta Q = subst K.toAddMonoidHom (R.delta U) := by
  rw [← a.induce_delta ha hb hs,← b.induce_delta hr hc hh]
  refine open_delta (f := o.path) (j := p.path) (k := k) (K := K) hs hh
    o.openPart p.openPart (fun y i => h y i) (fun x i => r x i)
    ((a.induce _).widen (o.onSet fun _ _ h => h)) ((b.induce _).widen (p.onSet fun _ _ h => h)) ?_
  rw [induce_twice,induce_twice,induce_twice,induce_twice]
  exact i

end
end OctonionRank.RankTwenty.Hilbert

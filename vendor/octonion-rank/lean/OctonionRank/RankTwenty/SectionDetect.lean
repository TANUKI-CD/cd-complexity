module

public import OctonionRank.RankTwenty.SectionClear

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

section
variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

variable {S : Set X} 

theorem detect_here (hm : Stable (B.action E) M) (hq : Q.Coherent) (hx : x ∈ S) :
    hull (detected_stable hm Q S) x = (hull hm ⊓ Q) x := by
  funext g
  apply Submodule.ext
  intro u
  constructor
  · rintro ⟨k,p,hp,hy,he⟩
    obtain ⟨ha,hb⟩ := mem_detected.mp he
    exact ⟨⟨_,_,hp,hy,ha⟩,Q.unscale (reg_form hp) hy (hb x hx)⟩
  intro hu
  obtain ⟨a,p,hp,hx',ha⟩ := (show LocalAt B M x g u from hu.1)
  obtain ⟨N,hn,he⟩ := hq
  obtain ⟨b,q,hq,hx'',hb⟩ := (he x g u).mp hu.2
  refine ⟨_,_,Cone.mul hp hq,mul_ne_zero hx' hx'',mem_detected.mpr ⟨?_,?_⟩⟩
  · rw [mul_comm,mul_smul,← add_assoc]
    exact hm.homogeneous hq ha
  intro y _
  rw [mul_smul,add_comm a,← add_assoc]
  exact he.mem (hn.stable.homogeneous hp hb) y

theorem detect_away (hm : Stable (B.action E) M) (hp : P.Coherent) (hq : Q.Coherent)
    (hs : P.Supported Q S) (ha : ∀ y ∈ S, hull hm y ≤ P y) :
    (hull hm).Supported (hull (detected_stable hm Q S)) S := by
  intro x hx
  obtain ⟨k,f,hf,hy,hh⟩ := clear_at hp hq (hs x hx).le
  funext g
  apply Submodule.ext
  intro u
  constructor
  · rintro ⟨a,p,hp,hx',hu⟩
    refine ⟨_,_,Cone.mul hp hf,mul_ne_zero hx' hy,mem_detected.mpr ⟨?_,?_⟩⟩
    · rw [mul_comm,mul_smul,← add_assoc]
      exact hm.homogeneous hf hu
    intro y h
    rw [mul_comm,mul_smul,← add_assoc]
    exact hh _ _ _ (ha y h _ (local_of_mem hu))
  rintro ⟨a,p,hp,hx',hu⟩
  exact ⟨_,_,hp,hx',(mem_detected.mp hu).1⟩

end System
end
variable {X ι : Type*} [DecidableEq ι] {B : Cone F (Degrees ι) X σ}
  {M N L : Pieces F (Degrees ι) (X → E)} {g h : Degrees ι}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V}

variable {S : Set X} [Finite ι] [Finite σ] [IsAlgClosed F]

theorem identity_compare (hp : P.Coherent) (hq : Q.Coherent)
    (hr : R.Coherent) {R' : System B E} (hr' : R'.Coherent)
    (hb : B.Complete) (hl : Q ≤ P) (hl' : R' ≤ R)
    (hs : P.Supported Q S) (hs' : R.Supported R' S)
    (he : ∀ x ∈ S, P x = R x) (he' : ∀ x ∈ S, Q x = R' x) :
    P.delta Q = R.delta R' := by
  apply comparison (φ := fun _ => LinearMap.id) hp hq hr hr' hb hl hl' hs hs'
  intro x hx
  have hi : ∀ u : X → E, act (fun _ => (LinearMap.id : E →ₗ[F] E)) u = u := fun _ => rfl
  constructor
  · intro g u hu
    rwa [hi,← he x hx]
  · intro g u _
    rw [hi,he' x hx]
  intro g u hu
  exact ⟨u,by rwa [he x hx],by rw [hi,sub_self]; exact Submodule.zero_mem _⟩

theorem detect_extension (hp : P.Coherent) (hq : Q.Coherent)
    (hb : B.Complete) (hl : Q ≤ P) (hs : P.Supported Q S)
    (hm : FinGen (B.action E) M) (he : ∀ x ∈ S, hull hm.stable x = P x) :
    Extension (series (index M (Q.detected S M))) (P.delta Q) := by
  have hn := detected_stable hm.stable Q S
  have hf := hm.sub hn (fun _ => inf_le_left)
  have hm' := hull_models hm.stable
  have hn' := hull_models hn
  have he' : ∀ x ∈ S, hull hn x = Q x := by
    intro x hx
    rw [detect_here hm.stable hq hx]
    funext g
    change hull hm.stable x g ⊓ Q x g = Q x g
    rw [he x hx,inf_eq_right.mpr (hl _ _)]
  have hc : hull hn ≤ hull hm.stable :=
    hn'.le fun x g u hu => hm'.mem (mem_detected.mp hu).1 x
  have eq := identity_compare ⟨_,hm,hm'⟩ ⟨_,hf,hn'⟩ hp hq hb hc hl
    (detect_away hm.stable hp hq hs (fun x hx => (he x hx).le)) hs he he'
  refine ⟨?_,delta_poly hp hq hb⟩
  rw [← eq]
  unfold TailZero
  filter_upwards [(hm'.extension hb hm).agree,(hn'.extension hb hf).agree] with a ha hb'
  change value (hull hm.stable).chi a - value (hull hn).chi a -
    value (series (index M _)) a = 0
  rw [ha,hb',series_value,series_value,series_value,index,Int.cast_sub,sub_self]

end System

end
end OctonionRank.RankTwenty.Hilbert

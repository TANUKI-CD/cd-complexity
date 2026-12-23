module

public import OctonionRank.RankTwenty.ConeIndex

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


open Filter

def Cone.near (B : Cone F Γ X σ) (x : X) : Filter X where
  sets := {S | ∃ h f, f ∈ B.forms h ∧ f x ≠ 0 ∧ ∀ y, f y ≠ 0 → y ∈ S}
  univ_sets := ⟨0,1,B.one,one_ne_zero,by simp⟩
  sets_of_superset := by
    rintro S T ⟨g,f,hf,hx,hs⟩ h
    exact ⟨g,f,hf,hx,fun y hy => h (hs y hy)⟩
  inter_sets := by
    rintro S T ⟨g,f,hf,hx,hs⟩ ⟨h,k,hk,hx',ht⟩
    exact ⟨_,_,Cone.mul hf hk,mul_ne_zero hx hx', fun y hy =>
      ⟨hs y (left_ne_zero_of_mul hy),ht y (right_ne_zero_of_mul hy)⟩⟩

theorem Cone.at_point {P : X → Prop} (h : ∀ᶠ y in B.near x, P y) : P x := by
  obtain ⟨_,_,_,hf,hp⟩ := h
  exact hp x hf

theorem Cone.near_nonzero (h : f ∈ B.forms g) (hx : f x ≠ 0) :
    ∀ᶠ y in B.near x, f y ≠ 0 := ⟨g,f,h,hx,fun _ h => h⟩

theorem LocalAt.clear (_hm : Stable (B.action E) M) (hf : f ∈ B.forms h)
    (hx : f x ≠ 0) (hu : LocalAt B M x (g+h) (f • u)) : LocalAt B M x g u := by
  obtain ⟨k,a,ha,hax,he⟩ := hu
  exact ⟨h+k,f*a,Cone.mul hf ha,mul_ne_zero hx hax,by
    rwa [mul_comm,mul_smul,← add_assoc]⟩

theorem LocalAt.congr (hu : LocalAt B M x g u) (hm : Stable (B.action E) M)
    (he : u =ᶠ[B.near x] v) : LocalAt B M x g v := by
  obtain ⟨h,f,hf,hx,hv⟩ := he
  have e : f • u = f • v := by
    funext y
    by_cases h : f y = 0
    · simp [h]
    exact congrArg (f y • ·) (hv y h)
  obtain ⟨k,a,ha,hax,hu⟩ := hu
  exact ⟨k+h,a*f,Cone.mul ha hf,mul_ne_zero hax hx,by
    rw [mul_smul,← e,smul_comm,← add_assoc]
    exact hm.homogeneous hf hu⟩

theorem LocalAt.add (hu : LocalAt B M x g u) (hv : LocalAt B M x g v)
    (hm : Stable (B.action E) M) : LocalAt B M x g (u+v) := by
  obtain ⟨h,f,hf,hx,hu⟩ := hu
  obtain ⟨k,a,ha,hax,hv⟩ := hv
  refine ⟨h+k,f*a,Cone.mul hf ha,mul_ne_zero hx hax,?_⟩
  rw [smul_add,mul_smul,mul_smul]
  apply Submodule.add_mem
  · rw [smul_comm,← add_assoc]
    exact hm.homogeneous ha hu
  rw [add_comm h,← add_assoc]
  exact hm.homogeneous hf hv

def Reg (B : Cone F Γ X σ) (x : X) (g : Γ) (f : X → F) := LocalAt B B.forms x g f

theorem Reg.smul (hf : Reg B x h f) (hu : LocalAt B M x g u)
    (hm : Stable (B.action E) M) : LocalAt B M x (g+h) (f • u) := by
  obtain ⟨a,p,hp,hx,hf⟩ := hf
  obtain ⟨b,q,hq,hx',hu⟩ := hu
  refine ⟨_,_,Cone.mul hq hp,mul_ne_zero hx' hx,?_⟩
  rw [mul_smul,smul_comm q p,smul_comm q f,← mul_smul,add_add_add_comm]
  exact hm.homogeneous hf hu

theorem LocalAt.trans (hu : LocalAt B M x g u) (hn : Stable (B.action E) N)
    (hl : ∀ a v, v ∈ M a → LocalAt B N x a v) : LocalAt B N x g u := by
  obtain ⟨h,f,hf,hx,hu⟩ := hu
  exact LocalAt.clear hn hf hx (hl _ _ hu)

theorem LocallyLe.trans (hl : LocallyLe B M N) (hl' : LocallyLe B N L)
    (hs : Stable (B.action E) L) : LocallyLe B M L :=
  fun x g u hu => (hl x g u hu).trans hs (hl' x)

end
end OctonionRank.RankTwenty.Hilbert

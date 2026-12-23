module

public import OctonionRank.RankTwenty.DoubleCompare

@[expose] public section


namespace OctonionRank.RankTwenty.Hilbert
open Module LinearMap
noncomputable section
variable {F Γ E V σ : Type*} [Field F] [AddCommGroup Γ]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

variable {X ι : Type*} {B : Cone F Γ X σ}
  {M N L : Pieces F Γ (X → E)} {g h : Γ}
  {f f' : X → F} {u v : X → E} {x : X} {i : σ}


namespace System
variable {P Q R : System B E} {T : System B V} 

variable {S : Set X}

theorem clear_seeds {G : Set (Γ × (X → E))} (hg : G.Finite)
    (hn : Stable (B.action E) N)
    (hl : ∀ p ∈ G, LocalAt B N x p.1 p.2) :
    ∃ k f, f ∈ B.forms k ∧ f x ≠ 0 ∧ ∀ p ∈ G, f • p.2 ∈ N (p.1+k) := by
  induction G, hg using Set.Finite.induction_on with
  | empty => exact ⟨0,1,B.one,one_ne_zero,by simp⟩
  | @insert p G _ _ ih =>
    obtain ⟨h,a,ha,hx,hp⟩ := hl p (Set.mem_insert _ _)
    obtain ⟨k,b,hb,hy,hG⟩ := ih fun q hq => hl q (Set.mem_insert_of_mem _ hq)
    refine ⟨_,_,Cone.mul ha hb,mul_ne_zero hx hy,?_⟩
    rintro q (rfl|hq)
    · rw [mul_comm,mul_smul,← add_assoc]
      exact hn.homogeneous hb hp
    rw [mul_smul,add_comm h,← add_assoc]
    exact hn.homogeneous ha (hG q hq)

theorem clear_map (hm : FinGen (B.action E) M) (hn : Stable (B.action E) N)
    (hl : ∀ g u, u ∈ M g → LocalAt B N x g u) :
    ∃ k f, f ∈ B.forms k ∧ f x ≠ 0 ∧ ∀ g u, u ∈ M g → f • u ∈ N (g+k) := by
  obtain ⟨G,hg,hi,he⟩ := hm.finite
  obtain ⟨k,f,hf,hx,hG⟩ := clear_seeds hg hn fun p hp => hl _ _ (hi p hp)
  refine ⟨k,f,hf,hx,fun g u hu => ?_⟩
  refine generated_induction (P := fun g u => f • u ∈ N (g+k)) (he _ hu)
    (fun a v hv => hG (a,v) hv) ?_ ?_ ?_ ?_
  · simp
  · intro a v w hv hw
    rw [smul_add]
    exact Submodule.add_mem _ hv hw
  · intro a r v hv
    rw [smul_comm]
    exact Submodule.smul_mem _ _ hv
  intro i a v hv
  rw [Cone.op,smul_comm,add_right_comm]
  exact hn i _ _ hv

theorem clear_at (hp : P.Coherent) (hq : Q.Coherent) (hl : P x ≤ Q x) :
    ∃ k f, f ∈ B.forms k ∧ f x ≠ 0 ∧ ∀ y g u, u ∈ P y g → f • u ∈ Q y (g+k) := by
  obtain ⟨M,hm,he⟩ := hp
  obtain ⟨N,hn,hj⟩ := hq
  obtain ⟨k,f,hf,hx,h⟩ := clear_map hm hn.stable
    fun g u hu => (hj _ _ _).mp (hl _ (he.mem hu x))
  refine ⟨k,f,hf,hx,fun y g u hu => ?_⟩
  obtain ⟨a,p,hp,hy,hu⟩ := (he _ _ _).mp hu
  refine (hj _ _ _).mpr ⟨a,p,hp,hy,?_⟩
  rw [smul_comm,add_right_comm]
  exact h _ _ hu

/-- Submodule detected only by the germs of the denominator along S. -/
def detected (Q : System B E) (S : Set X) (M : Pieces F Γ (X → E)) :
    Pieces F Γ (X → E) := fun g => M g ⊓ ⨅ y ∈ S, Q y g

theorem mem_detected : u ∈ Q.detected S M g ↔ u ∈ M g ∧ ∀ y ∈ S, u ∈ Q y g := by
  simp [detected,Submodule.mem_iInf]

theorem detected_stable (hm : Stable (B.action E) M) (Q : System B E) (S : Set X) :
    Stable (B.action E) (Q.detected S M) := by
  intro i g u hu
  obtain ⟨h,h'⟩ := mem_detected.mp hu
  exact mem_detected.mpr ⟨hm i _ _ h,fun y hy => Q.stable y i _ _ (h' y hy)⟩

end System

end
end OctonionRank.RankTwenty.Hilbert
